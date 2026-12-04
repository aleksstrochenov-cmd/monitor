#!/usr/bin/env python3
"""Funding Capture V1.6 (five venues, 10-minute entry window, skip history): read-only, one scan per invocation. No order placement.
All rates and fee rates are fractions; all timestamps are UTC Unix seconds.
Unknown data fails closed. No old Git history or paper-trading dependency.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
from dataclasses import dataclass, asdict, replace
from collections import Counter
from datetime import datetime, timezone
from decimal import Decimal as D, ROUND_FLOOR
from itertools import combinations
import json
import logging
import math
import os
from pathlib import Path
import re
import time
from typing import Optional
import requests

LOG = logging.getLogger('funding_capture')
NOTIONAL = float(os.getenv('FC_NOTIONAL_PER_LEG_USD', '100'))
MIN_NET = float(os.getenv('FC_MIN_NET_PCT', '0.10')) / 100
RESERVE = float(os.getenv('FC_SPREAD_RESERVE_PCT', '0.10')) / 100
WINDOW = 600
MIN_ENTRY = 60
EXIT_DELAY = 30
MAX_AGE = 90
BOOK_MAX_AGE = 30
HISTORY_TTL = 48 * 3600
HISTORY_MAX_BYTES = 5 * 1024 * 1024
HISTORY_DETAILS_PER_SCAN = 200
MAX_BASIS = 0.05  # contract-identity / excessive basis sanity guard
MAX_BOOKS = int(os.getenv('FC_MAX_BOOKS', '40'))
STATE = Path(os.getenv('FC_STATE_PATH', 'state/funding_capture.json'))
# Conservative public base-tier estimates; fractions, one fill. Where available,
# the instrument's published taker rate is used, not a promotional assumption.
# User may override a venue via FC_FEE_<VENUE>_PCT (percent, not fraction).
FEES = {'aster': .001, 'bybit': .00055, 'bitget': .0006,
        'mexc': .0008, 'hyperliquid': .00045, 'lighter': 0.,
        'dydx': .0005, 'edgex': .00055, 'arcus': .00045,
        'variational': 0., 'reya': .0003}
BASE = {'aster': 'https://fapi.asterdex.com', 'bybit': 'https://api.bybit.com',
        'bitget': 'https://api.bitget.com', 'mexc': 'https://contract.mexc.com',
        'hyperliquid': 'https://api.hyperliquid.xyz',
        'lighter': 'https://mainnet.zklighter.elliot.ai',
        'dydx': 'https://indexer.dydx.trade/v4',
        'edgex': 'https://edgex-prod-v2.edgex.exchange',
        'arcus': 'https://api.arcus.xyz',
        'variational': 'https://omni-client-api.prod.ap-northeast-1.variational.io',
        'reya': 'https://api.reya.xyz/v2'}


def num(x):
    if x is None or isinstance(x, bool): return None
    try:
        f = float(x)
        return f if math.isfinite(f) else None
    except (ValueError, TypeError, OverflowError): return None


def pos(x):
    n = num(x)
    return n if n is not None and n > 0 else None


def timestamp(x):
    n = num(x)
    if n is not None:
        while n > 1e11: n /= 1000
        return int(n) if n > 1e9 else None
    try:
        dt = datetime.fromisoformat(str(x).replace('Z', '+00:00'))
        return int(dt.timestamp()) if dt.tzinfo else None
    except (ValueError, TypeError): return None


def hour_after(t): return (int(t) // 3600 + 1) * 3600


def utc(t): return datetime.fromtimestamp(t, timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')


def asset_of(s):
    s = str(s or '').upper().strip()
    for suffix in ('RUSDPERP', '-USDT-PERP', '-USDC-PERP', '-USD-PERP', '-PERP', '_USDT', '-USDT', '-USDC', '-USD', 'USDT', 'RUSD'):
        if s.endswith(suffix):
            s = s[:-len(suffix)]; break
    return s if re.fullmatch(r'[A-Z0-9][A-Z0-9.]{0,30}', s) else None


def fee(venue, published=None):
    override = os.getenv('FC_FEE_' + venue.upper() + '_PCT')
    f = num(override)
    if override is not None:
        if f is None or f < 0: raise ValueError(f'Invalid fee override: {venue}')
        return f / 100
    p = num(published)
    if p is not None and p >= 0:
        # Avoid assuming promotional or lower fees for MEXC API/manual and edgeX.
        return max(p, FEES[venue]) if venue in ('mexc', 'edgex') else p
    return FEES[venue]


def http(v, path, params=None, body=None):
    url = BASE[v] + path
    headers = {'User-Agent': 'FundingCapture/1.0', 'Accept': 'application/json', 'Cache-Control': 'no-cache'}
    r = requests.get(url, params=params, headers=headers, timeout=(4, 8)) if body is None else requests.post(url, json=body, headers=headers, timeout=(4, 8))
    r.raise_for_status()
    data = r.json()
    if isinstance(data, dict):
        if data.get('success') is False or data.get('retCode', 0) not in (0, '0', None):
            raise ValueError(f'{v}: API rejected request')
        if 'code' in data and str(data['code']) not in ('0','00000','200','SUCCESS'):
            raise ValueError(f'{v}: API code {data["code"]}')
    return data


def rows(x, *keys):
    if isinstance(x, list): return [r for r in x if isinstance(r, dict)]
    if not isinstance(x, dict): return []
    for k in keys:
        if k in x:
            val = x[k]
            if isinstance(val, list): return rows(val)
            if isinstance(val, dict): return [dict(r, _key=k) for k,r in val.items() if isinstance(r,dict)]
    return []


@dataclass(frozen=True)
class Market:
    venue: str
    symbol: str
    asset: str
    rate: float                 # next settlement fraction; hourly fraction if continuous
    next_at: Optional[int]
    interval: Optional[int]     # seconds, None for continuous
    mark: float
    step: Optional[float]       # base units, not number of contracts
    min_qty: float
    min_usd: float
    fee: float
    observed: float
    continuous: bool = False
    contract: float = 1.0       # MEXC base units / contract
    market_id: str = ''
    note: str = ''
    rfq_bid: Optional[float] = None  # indicative USD 1k quote, not book depth
    rfq_ask: Optional[float] = None
    rfq_at: Optional[int] = None
    rfq_issue: str = ""
    rfq_age_at_collection: Optional[float] = None
    @property
    def key(self): return f'{self.venue}:{self.symbol}'


def market(v, symbol, rate, nxt, interval, mark, step, min_qty=0, min_usd=0,
           *, base=None, published_fee=None, continuous=False, contract=1., market_id='', note='', observed=None):
    a = str(base).upper().strip() if base else asset_of(symbol)
    if a and not re.fullmatch(r'[A-Z0-9][A-Z0-9.]{0,30}',a): a=None
    r, p = num(rate), pos(mark)
    if not a or r is None or p is None or abs(r) > .25: return None
    return Market(v, str(symbol), a, r, timestamp(nxt), int(interval) if interval and interval > 0 else None,
                  p, pos(step), num(min_qty) or 0., num(min_usd) or 0., fee(v,published_fee),
                  time.time() if observed is None else observed, continuous, contract, str(market_id), note)


def bybit():
    v='bybit'; meta={}; cursor=''; seen=set()
    for _ in range(10):
        p={'category':'linear','limit':1000}
        if cursor: p['cursor']=cursor
        d=http(v,'/v5/market/instruments-info',p)['result']
        for r in d['list']:
            if r.get('status')=='Trading' and r.get('contractType')=='LinearPerpetual' and r.get('settleCoin')=='USDT': meta[r['symbol']]=r
        cursor=d.get('nextPageCursor')
        if not cursor: break
        if cursor in seen: raise ValueError('Bybit repeated pagination cursor')
        seen.add(cursor)
    else: raise ValueError('Bybit instrument pagination incomplete')
    data=http(v,'/v5/market/tickers',{'category':'linear'})
    out=[]
    for r in data['result']['list']:
        m=meta.get(r['symbol'])
        if not m: continue
        lot=m['lotSizeFilter']; interval=pos(m.get('fundingInterval'))
        out.append(market(v,r['symbol'],r.get('fundingRate'),r.get('nextFundingTime'),interval*60 if interval else None,
                          r.get('markPrice'),lot.get('qtyStep'),lot.get('minOrderQty'),lot.get('minNotionalValue'),base=m['baseCoin'],observed=timestamp(data.get('time')) or time.time()))
    return out


def aster():
    v='aster'; meta={r['symbol']:r for r in http(v,'/fapi/v1/exchangeInfo')['symbols']
                     if r.get('status')=='TRADING' and r.get('contractType')=='PERPETUAL' and r.get('quoteAsset')=='USDT'}
    data=http(v,'/fapi/v1/premiumIndex'); out=[]
    for r in rows(data):
        m=meta.get(r['symbol'])
        if not m: continue
        filters={f['filterType']:f for f in m.get('filters',[])}; lot=filters.get('MARKET_LOT_SIZE') or filters.get('LOT_SIZE',{})
        out.append(market(v,r['symbol'],r.get('lastFundingRate'),r.get('nextFundingTime'),None,r.get('markPrice'),
                          lot.get('stepSize') or filters.get('LOT_SIZE',{}).get('stepSize'),lot.get('minQty'),
                          filters.get('MIN_NOTIONAL',{}).get('notional'),base=m['baseAsset'],note='Aster: conservative Group B taker fee'))
    return out


def bitget():
    v='bitget'; p={'productType':'USDT-FUTURES'}
    meta={r['symbol']:r for r in http(v,'/api/v2/mix/market/contracts',p)['data']
          if r.get('symbolType')=='perpetual' and r.get('symbolStatus')=='normal' and r.get('quoteCoin')=='USDT'}
    data=http(v,'/api/v2/mix/market/tickers',p)['data']; out=[]
    for r in data:
        m=meta.get(r['symbol'])
        if not m: continue
        i=pos(m.get('fundInterval'))
        out.append(market(v,r['symbol'],r.get('fundingRate'),r.get('nextFundingTime'),i*3600 if i else None,
                          r.get('markPrice'),m.get('sizeMultiplier'),m.get('minTradeNum'),m.get('minTradeUSDT'),base=m['baseCoin'],published_fee=m.get('takerFeeRate')))
    return out


def mexc():
    v='mexc'; meta={r['symbol']:r for r in rows(http(v,'/api/v1/contract/detail'),'data')
                    if str(r.get('state'))=='0' and r.get('settleCoin')=='USDT'}
    out=[]
    for r in rows(http(v,'/api/v1/contract/ticker'),'data'):
        m=meta.get(r['symbol']); c=pos(m.get('contractSize')) if m else None
        if not c: continue
        step=pos(m.get('volUnit')); minimum=pos(m.get('minVol'))
        out.append(market(v,r['symbol'],r.get('fundingRate'),None,None,r.get('fairPrice'),float(D(str(step))*D(str(c))) if step else None,
                          minimum*c if minimum else 0,base=m.get('baseCoin'),published_fee=m.get('takerFeeRate'),contract=c,
                          note='MEXC exact schedule fetched for candidates'))
    return out


def hyperliquid():
    v='hyperliquid'; meta, ctx=http(v,'/info',body={'type':'metaAndAssetCtxs'}); out=[]; now=time.time()
    for m,r in zip(meta['universe'],ctx):
        if m.get('isDelisted') or ':' in m['name']: continue
        out.append(market(v,m['name'],r.get('funding'),hour_after(now),3600,r.get('markPx'),10**(-int(m['szDecimals'])),min_usd=10,base=m['name'],observed=now))
    return out


def dydx():
    v='dydx'; data=http(v,'/perpetualMarkets')['markets']; now=time.time(); out=[]
    for sym,r in data.items():
        if r.get('status')!='ACTIVE' or not sym.endswith('-USD'): continue
        out.append(market(v,sym,r.get('nextFundingRate'),r.get('nextFundingAt') or hour_after(now),3600,
                          r.get('oraclePrice'),r.get('stepSize'),r.get('stepSize'),base=sym[:-4],observed=now))
    return out


def arcus():
    v='arcus'; out=[]
    for r in rows(http(v,'/v1/markets'),'markets'):
        if r.get('status')!='ONLINE' or r.get('category')!='CRYPTO': continue
        out.append(market(v,r.get('marketDisplayName'),r.get('nextFundingRate'),r.get('nextFundingAt'),3600,
                          r.get('markPrice'),r.get('stepSize'),min_usd=r.get('minOrderNotional'),market_id=r.get('marketId','')))
    return out


def lighter_ws():
    # WS current_funding_rate is percent per hour, NOT a decimal fraction or 8h rate.
    import websocket
    v='lighter'; data=http(v,'/api/v1/orderBookDetails'); meta={str(r['market_id']):r for r in rows(data,'order_book_details')
        if r.get('market_type','perp')=='perp' and r.get('status')=='active'}
    ws=websocket.create_connection('wss://mainnet.zklighter.elliot.ai/stream?readonly=true',timeout=6,suppress_origin=True)
    try:
        ws.send(json.dumps({'type':'subscribe','channel':'market_stats/all'})); stats={}; deadline=time.monotonic()+10
        while time.monotonic()<deadline:
            msg=json.loads(ws.recv())
            if msg.get('type')=='ping': ws.send(json.dumps({'type':'pong'})); continue
            payload=msg.get('market_stats')
            if isinstance(payload,dict):
                if 'market_id' in payload: stats[str(payload['market_id'])]=payload
                else: stats.update({str(k):r for k,r in payload.items() if isinstance(r,dict)})
            if stats and (len(stats)>=len(meta)*.8 or msg.get('type') in ('subscribed/market_stats','subscribed/market_stats/all')): break
    finally: ws.close()
    out=[]; now=time.time(); missing=0; invalid_time=0
    for mid,r in stats.items():
        m=meta.get(mid); rate=num(r.get('current_funding_rate')); last=timestamp(r.get('funding_timestamp'))
        if not m or rate is None: missing+=1; continue
        if last is None or not 0<=now-last<3600: invalid_time+=1; continue
        dec=num(m.get('size_decimals',m.get('supported_size_decimals'))); step=10**(-int(dec)) if dec is not None and 0<=dec<=12 and dec==int(dec) else None
        out.append(market(v,m['symbol'],rate/100,last+3600,3600,r.get('mark_price'),step,m.get('min_base_amount'),m.get('min_quote_amount'),market_id=mid,observed=now,note='WS market_stats readonly'))
    LOG.info('Lighter WS readonly: metadata=%d stats=%d usable=%d missing_meta_or_rate=%d invalid_funding_timestamp=%d',len(meta),len(stats),sum(m is not None for m in out),missing,invalid_time)
    return out


def lighter():
    # Prefer the hourly WS forecast. REST returns a different rate basis;
    # REST rate is documented as an 8h-equivalent fraction; keep it diagnostic-only
    # until freshness and equivalence to the live settlement forecast are verified.
    try:
        ms=[m for m in lighter_ws() if m is not None]
        if ms: return ms
        LOG.warning('Lighter WS returned no usable funding rows')
    except Exception as e:
        LOG.warning('Lighter WS readonly failed: %s: %s; response=%s',type(e).__name__,str(e)[:250],str(getattr(e,'resp_body',None))[:300])
    return lighter_rest_observation()


def lighter_rest_observation():
    v='lighter'; data=http(v,'/api/v1/orderBookDetails')
    meta={str(r['market_id']):r for r in rows(data,'order_book_details')
          if r.get('market_type','perp')=='perp' and r.get('status')=='active'}
    rs=rows(http(v,'/api/v1/funding-rates'),'funding_rates'); out=[]; now=time.time()
    own=[r for r in rs if str(r.get('exchange','')).lower()=='lighter']
    LOG.info('Lighter REST diagnostics: active markets=%d own funding rows=%d (forecast freshness not verified)',len(meta),len(own))
    for r in own:
        mid=str(r.get('market_id')); m=meta.get(mid); raw=num(r.get('rate'))
        if not m or raw is None: continue
        # 8h-equivalent decimal -> hourly decimal. No step means no signal until live forecast freshness verified.
        mark=m.get('mark_price') or m.get('last_trade_price')
        out.append(market(v,m['symbol'],raw/8,hour_after(now),3600,mark,None,market_id=mid,observed=now,
                          note='WATCH ONLY: REST 8h rate / 8, freshness not verified against WS'))
    return out


def edgex():
    v='edgex'; meta=http(v,'/api/v2/public/meta/getMetaData')['data']; out=[]
    contracts={str(r['contractId']):r for r in meta['contractList'] if r.get('enableTrade') and r.get('enableOpenPosition')}
    # All-contract endpoint; no per-market storm. The API exposes last completed
    # fundingTime + interval as well as a forecast, NOT the settled ticker rate.
    for r in rows(http(v,'/api/v2/public/funding/getLatestFundingRate'),'data'):
        mid=str(r.get('contractId')); m=contracts.get(mid); i=pos(r.get('fundingRateIntervalMin'))
        if not m or not i or not m['contractName'].endswith('USDT'): continue
        t=timestamp(r.get('fundingTime')); observed=timestamp(r.get('fundingTimestamp'))
        if t is None or observed is None or abs(time.time()-observed)>120: continue
        nxt=t+int(i*60)
        out.append(market(v,m['contractName'],r.get('forecastFundingRate'),nxt,i*60,r.get('oraclePrice'),m.get('stepSize'),m.get('minOrderSize'),published_fee=m.get('defaultTakerFeeRate'),market_id=mid,observed=observed))
    return out


def variational():
    # Official legacy v2 stats: next.interval_rate is a fraction per settlement.
    # Public RFQ quotes are indicative, cached up to 600s; do not extend the
    # 30s signal threshold or synthesize execution prices from mark price.
    v='variational'; out=[]; diag=Counter(); ages=[]; examples=[]
    data=http(v,'/metadata/v2/stats'); now=time.time()
    for r in rows(data,'listings'):
        if r.get('contract_type')!='perpetual': continue
        f=r.get('funding') or {}; nxt=timestamp(f.get('next_timestamp'))
        rate=num((f.get('next') or {}).get('interval_rate'))
        i=pos(f.get('interval_seconds'))
        if rate is None or not nxt or nxt<=now or not i or not 3600<=i<=28800:
            diag['invalid_funding']+=1; continue
        m=market(v,r.get('ticker'),rate,nxt,i,r.get('mark_price'),None,observed=now,
                 note='INDICATIVE RFQ $1k; manual size and execution check required')
        if not m: diag['invalid_market']+=1; continue
        quotes=r.get('quotes') or {}; qt=timestamp(quotes.get('updated_at')); q=quotes.get('size_1k') or {}
        bid,ask=pos(q.get('bid')),pos(q.get('ask')); age=now-qt if qt else None
        if age is not None: ages.append(age)
        if not quotes: reason='no_quotes_object'
        elif not qt: reason='missing_or_invalid_timestamp'
        elif not bid or not ask: reason='missing_or_invalid_size_1k'
        elif bid>ask: reason='crossed_quote'
        elif age< -5: reason='future_timestamp'
        elif age>600: reason='older_than_600s'
        elif age>BOOK_MAX_AGE: reason='older_than_30s'
        else: reason='fresh'; m=replace(m,rfq_bid=bid,rfq_ask=ask,rfq_at=qt)
        m=replace(m,rfq_issue=reason,rfq_age_at_collection=age)
        diag[reason]+=1
        if quotes.get('base'): diag['has_base_quote']+=1
        if reason!='fresh': examples.append((abs(rate),m.symbol,reason,round(age,1) if age is not None else None))
        out.append(m)
    ages.sort()
    LOG.info('Variational: perpetuals=%d fresh_indicative_rfq=%d rfq_diagnostics=%s age_min_median_max_seconds=%s',
             len(out),diag['fresh'],json.dumps(dict(diag),sort_keys=True),
             [round(ages[0],1),round(ages[len(ages)//2],1),round(ages[-1],1)] if ages else None)
    LOG.info('Variational: strongest unavailable RFQs (abs funding fraction, symbol, reason, age_s): %s',sorted(examples,reverse=True)[:5])
    return out


def reya_rows(data, source):
    # MarketSummary.fundingRate is hourly percentage points, accrued continuously.
    out=[]; now=time.time(); stale=0
    for r in rows(data,'perpMarkets','markets','data'):
        rate=num(r.get('fundingRate')); sym=r.get('symbol'); observed=timestamp(r.get('updatedAt'))
        if rate is None or not sym or r.get('status')!='TRADING': continue
        if observed is None or not -5<=now-observed<=MAX_AGE: stale+=1; continue
        price_at=timestamp(r.get('pricesUpdatedAt'))
        mark=pos(r.get('markPrice'))
        if not mark or not price_at or not -5<=now-price_at<=MAX_AGE: continue
        out.append(market('reya',sym,rate/100,None,None,mark,None,
                          continuous=True,observed=min(observed,price_at),note=f'{source}, awaiting market definition and fee tier'))
    LOG.info('Reya %s: usable=%d stale_or_missing_timestamp=%d',source,sum(m is not None for m in out),stale)
    return [m for m in out if m is not None]


def reya_enrich(markets):
    # Current v2 CLOB schema: qtyStepSize and minOrderQty are base units.
    # No guessed lot sizes or default fee if reference endpoint fails.
    try:
        defs={r['symbol']:r for r in rows(http('reya','/perpMarketDefinitions'),'data') if r.get('symbol')}
        tiers=rows(http('reya','/feeTiers'),'data')
        rates=[num(r.get('takerFee')) for r in tiers if r.get('tierType')=='REGULAR' and str(r.get('tierId'))=='0']
        rates=[r for r in rates if r is not None and 0<=r<=.02]
        if not rates: raise ValueError('missing regular tier 0 fee')
        base_fee=max(rates)
    except Exception as e:
        LOG.warning('Reya reference data unavailable: %s: %s',type(e).__name__,str(e)[:160]); return markets
    out=[]
    for m in markets:
        d=defs.get(m.symbol,{})
        step=pos(d.get('qtyStepSize')); minimum=pos(d.get('minOrderQty')); cap=pos(d.get('oiCap'))
        if d.get('status')=='TRADING' and step and minimum and cap:
            out.append(replace(m,step=step,min_qty=minimum,fee=fee('reya',base_fee),market_id=str(d.get('marketId','')),note=m.note.split(',')[0]+', CLOB reference verified'))
        else: out.append(m)
    LOG.info('Reya: reference_verified=%d/%d regular_taker=%.4f%%',sum(bool(m.step) for m in out),len(out),base_fee*100)
    return out


def access_diagnostic(status, headers=None, body=None):
    # Only emit allowlisted metadata; do not dump HTML, cookies, or credentials.
    headers={str(k).lower():str(v) for k,v in (headers or {}).items()}
    if isinstance(body,bytes): body=body.decode('utf-8','replace')
    sample=str(body or '')[:32000].lower()
    markers=[]
    if re.search(r'\b1020\b',sample) and ('cloudflare' in sample or 'cf-ray' in headers): markers.append('cloudflare_1020_possible')
    if any(x in sample for x in ('not available in your region','not available in your country','geo-block','geoblock','geographic restriction','restricted jurisdiction')): markers.append('geographic_restriction_text')
    if 'captcha' in sample or 'challenge-platform' in sample or 'just a moment' in sample or headers.get('cf-mitigated')=='challenge': markers.append('challenge_text')
    if 'access denied' in sample or 'forbidden' in sample: markers.append('access_denied_text')
    safe={k:re.sub(r'[^a-zA-Z0-9 ._:/;=+-]','?',headers[k])[:120] for k in ('server','content-type','cf-ray','cf-mitigated','retry-after','x-request-id') if k in headers}
    return {'status':status,'headers':safe,'markers':markers}


def reya_ws_observation():
    # Official public channel (AsyncAPI 3.7.19). One bounded subscription, no trading.
    import websocket
    channel='/v2/perpMarkets/summary'
    try:
        ws=websocket.create_connection('wss://ws.reya.xyz/',timeout=5)
    except websocket.WebSocketBadStatusException as e:
        diag=access_diagnostic(e.status_code,e.resp_headers,e.resp_body)
        LOG.warning('Reya WS access diagnostic %s',json.dumps(diag))
        raise RuntimeError(f'Reya WS handshake HTTP {e.status_code}: {diag}') from None
    try:
        ws.send(json.dumps({'type':'subscribe','channel':channel,'id':'funding-scan'}))
        deadline=time.monotonic()+8
        while time.monotonic()<deadline:
            ws.settimeout(max(.1,min(4,deadline-time.monotonic())))
            msg=json.loads(ws.recv())
            if not isinstance(msg,dict): continue
            if msg.get('type')=='error': raise ValueError('Reya WS subscription error: '+str(msg.get('message'))[:180])
            if msg.get('channel')!=channel: continue
            if msg.get('type')=='subscribed': payload=msg.get('contents')
            elif msg.get('type')=='channel_data': payload=msg.get('data')
            else: continue
            result=reya_rows(payload,'WS')
            if result: return result
        raise ValueError('Reya WS: no fresh market summary in time window')
    finally: ws.close()


def reya():
    try:
        result=reya_rows(http('reya','/perpMarkets/summary'),'REST')
        if result: return reya_enrich(result)
        LOG.warning('Reya REST returned no fresh market rows')
    except requests.HTTPError as e:
        response=e.response
        if response is not None:
            diag=access_diagnostic(response.status_code,response.headers,response.content)
            LOG.warning('Reya REST access diagnostic %s',json.dumps(diag))
        else: LOG.warning('Reya REST HTTP error: no response metadata')
    except Exception as e:
        LOG.warning('Reya REST failed: %s: %s',type(e).__name__,str(e)[:250])
    return reya_enrich(reya_ws_observation())


# Only these five venues are polled. Legacy adapters remain dormant for reuse.
ACTIVE_VENUES=('hyperliquid','variational','lighter','aster','reya')
ADAPTERS={v:globals()[v] for v in ACTIVE_VENUES}


def collect():
    markets={}; health={}
    with cf.ThreadPoolExecutor(max_workers=len(ADAPTERS)) as pool:
        tasks={pool.submit(fn):v for v,fn in ADAPTERS.items()}
        for f in cf.as_completed(tasks):
            v=tasks[f]
            try:
                ms=[m for m in f.result() if m is not None]
                for m in ms: markets[m.key]=m
                health[v]={'markets':len(ms),'timed':sum(m.next_at is not None or m.continuous for m in ms),
                           'size_verified':sum(m.step is not None for m in ms)}
                if v=='variational':
                    health[v]['mode']='INDICATIVE_MANUAL_ONLY'
                    health[v]['fresh_rfq']=sum(bool(m.rfq_at) for m in ms)
                if v=='reya': health[v]['mode']='CLOB' if any(m.step for m in ms) else 'WATCH_ONLY: missing reference data'
                if v=='reya': health[v]['source']='WS' if any('WS,' in m.note for m in ms) else 'REST'
                elif v=='lighter': health[v]['mode']='WS' if any(m.step for m in ms) else 'WATCH_ONLY: REST fallback, forecast freshness not verified'
                future=[m.next_at for m in ms if m.next_at and m.next_at>time.time()]
                health[v]['next_funding_utc']=utc(min(future)) if future else None
                if not ms: health[v]['error']='no usable rows; check API schema/status'
            except Exception as e:
                health[v]={'markets':0,'error':f'{type(e).__name__}: {str(e)[:250]}'}
                if v in ('variational','reya'): health[v]['mode']='WATCH_ONLY'
            LOG.info('%s %s',v,health[v])
    return markets,health


def refresh_schedule(m):
    # MEXC bulk ticker has no reliable next settlement. For each shortlisted
    # asset verify via the dedicated funding endpoint. Never invent zero expense.
    if m.venue=='mexc':
        r=http('mexc','/api/v1/contract/funding_rate/'+m.symbol)['data']; rate=num(r.get('fundingRate')); nxt=timestamp(r.get('nextSettleTime')); i=pos(r.get('collectCycle'))
        if rate is None or not nxt or not i: raise ValueError('MEXC missing funding schedule')
        return replace(m,rate=rate,next_at=nxt,interval=int(i*3600),observed=time.time())
    if m.venue=='bitget' and not m.next_at:
        rs=http('bitget','/api/v2/mix/market/current-fund-rate',{'symbol':m.symbol,'productType':'USDT-FUTURES'})['data']; r=rs[0]; rate=num(r.get('fundingRate')); nxt=timestamp(r.get('nextUpdate')); i=pos(r.get('fundingRateInterval'))
        if rate is None or not nxt or not i: raise ValueError('Bitget missing funding schedule')
        return replace(m,rate=rate,next_at=nxt,interval=int(i*3600),observed=time.time())
    return m


def raw_book(m):
    v,s=m.venue,m.symbol
    if v=='bybit':
        r=http(v,'/v5/market/orderbook',{'category':'linear','symbol':s,'limit':50})['result']; return r['b'],r['a'],1.
    if v=='aster':
        r=http(v,'/fapi/v1/depth',{'symbol':s,'limit':50}); return r['bids'],r['asks'],1.
    if v=='bitget':
        r=http(v,'/api/v2/mix/market/merge-depth',{'symbol':s,'productType':'USDT-FUTURES','limit':'50','precision':'scale0'})['data']; return r['bids'],r['asks'],1.
    if v=='mexc':
        r=http(v,'/api/v1/contract/depth/'+s,{'limit':50})['data']; return r['bids'],r['asks'],m.contract
    if v=='hyperliquid':
        r=http(v,'/info',body={'type':'l2Book','coin':s}); return r['levels'][0],r['levels'][1],1.
    if v=='dydx':
        r=http(v,'/orderbooks/perpetualMarket/'+s); return r['bids'],r['asks'],1.
    if v=='arcus':
        r=http(v,'/v1/l2OrderBook/'+s); r=r.get('orderBook',r); return r['bids'],r['asks'],1.
    if v=='lighter':
        r=http(v,'/api/v1/orderBookOrders',{'market_id':m.market_id,'limit':50}); return r['bids'],r['asks'],1.
    if v=='reya':
        r=http(v,'/market/'+s+'/depth',{'limit':50})
        ts=timestamp(r.get('updatedAt'))
        if r.get('type')!='SNAPSHOT' or r.get('symbol')!=s or not ts or not -5<=time.time()-ts<=BOOK_MAX_AGE: raise ValueError('Reya stale or invalid depth snapshot')
        return r['bids'],r['asks'],1.
    if v=='edgex':
        r=http(v,'/api/v2/public/quote/getDepth',{'contractId':m.market_id,'level':15})['data'][0]; return r['bids'],r['asks'],1.
    raise ValueError('No verified executable public depth')


def levels(raw, factor):
    out=[]
    for x in raw:
        if isinstance(x,dict): p=pos(x.get('price',x.get('px'))); q=pos(x.get('remaining_base_amount',x.get('size',x.get('sz',x.get('qty')))))
        elif isinstance(x,(list,tuple)) and len(x)>=2: p,q=pos(x[0]),pos(x[1])
        else: continue
        if p and q: out.append((p,q*factor))
    return out


@dataclass(frozen=True)
class Book:
    bids: tuple
    asks: tuple
    observed: float
    indicative: bool = False


def rfq_ready(m):
    return m.venue=='variational' and m.rfq_at and m.rfq_bid and m.rfq_ask and m.rfq_bid<=m.rfq_ask and -5<=time.time()-m.rfq_at<=BOOK_MAX_AGE


def get_book(m):
    if m.venue=='variational':
        if not rfq_ready(m): raise ValueError('Variational stale/missing indicative RFQ')
        # Estimate using the larger $1k RFQ, not a genuine executable depth.
        # Cap at quoted notional; actual $100 size/price must be checked manually.
        q=1000/max(m.rfq_bid,m.rfq_ask)
        return Book(((m.rfq_bid,q),),((m.rfq_ask,q),),m.rfq_at,True)
    b,a,f=raw_book(m); bids=tuple(sorted(levels(b,f),reverse=True)); asks=tuple(sorted(levels(a,f)))
    if not bids or not asks or bids[0][0]>asks[0][0]: raise ValueError('empty/crossed book')
    return Book(bids,asks,time.time())


def diagnostic_books(markets):
    # Test one liquid BTC market per enabled orderbook venue without requiring an anomaly.
    # Only called in dry-run; never creates a signal or counts against trading book budget.
    for venue in ACTIVE_VENUES:
        m=next((x for x in markets.values() if x.venue==venue and x.asset=='BTC' and (x.step or rfq_ready(x))),None)
        if not m:
            LOG.warning('BOOK PROBE %s: no eligible BTC market',venue); continue
        try:
            b=get_book(m); q=NOTIONAL/m.mark
            buy=vwap(b.asks,q); sell=vwap(b.bids,q)
            if buy is None or sell is None: raise ValueError('insufficient depth for diagnostic notional')
            LOG.info('BOOK PROBE %s %s OK mode=%s bids=%d asks=%d buy=%.8g sell=%.8g',venue,m.symbol,'INDICATIVE_RFQ' if b.indicative else 'CLOB',len(b.bids),len(b.asks),buy,sell)
        except Exception as e:
            LOG.warning('BOOK PROBE %s %s FAILED %s: %s',venue,m.symbol,type(e).__name__,str(e)[:200])


def vwap(ls,q):
    remain=q; cost=0.
    for price,size in ls:
        take=min(remain,size); cost+=take*price; remain-=take
        if remain<=q*1e-10: return cost/q
    return None


def shared_qty(a,b):
    # Variational quantity increment is not public; use hedge leg's grid only
    # for the explicitly conditional manual estimate, never for auto-execution.
    xstep=a.step or (b.step if rfq_ready(a) else None)
    ystep=b.step or (a.step if rfq_ready(b) else None)
    if not xstep or not ystep: return None
    # Exact common multiple of decimal quantity steps; round down so both
    # notionals stay near $100, with no residual delta from lot rounding.
    x,y=D(str(xstep)),D(str(ystep)); scale=10**max(0,-x.as_tuple().exponent,-y.as_tuple().exponent)
    grid=D(math.lcm(int(x*scale),int(y*scale)))/D(scale)
    q=float((D(str(NOTIONAL/max(a.mark,b.mark)))/grid).to_integral_value(rounding=ROUND_FLOOR)*grid)
    if q<=0 or q<max(a.min_qty,b.min_qty): return None
    if q*min(a.mark,b.mark)<NOTIONAL*.80: return None
    if q*a.mark<a.min_usd or q*b.mark<b.min_usd: return None
    return q


def funding(m,side,entry,exit_at,q):
    """Signed cash flow during holding window; unknown schedule is not zero."""
    sign=1 if side=='SHORT' else -1
    if m.continuous: return sign*m.rate*q*m.mark*(exit_at-entry)/3600
    if not m.next_at or m.next_at<=entry: return None
    if m.next_at>exit_at: return 0.
    # A missing interval is acceptable for a single payment in a <=630-second
    # window; Aster's documented funding cadence is >=1h. Other unknowns fail.
    if m.interval is None and m.venue!='aster': return None
    if m.interval is not None and m.interval<60: return None
    count=1 if not m.interval else 1+(exit_at-m.next_at)//m.interval
    return sign*m.rate*q*m.mark*count


def evaluate(short,long,event,now,books=None,why=None):
    # Optional diagnostic sink; existing callers still receive a route or None.
    def reject(code, **details):
        if why is not None: why.update(reason=code, **details)
        return None
    if short.venue==long.venue or short.asset!=long.asset: return reject('ASSET_MISMATCH')
    basis=abs(short.mark/long.mark-1)
    if basis>MAX_BASIS: return reject('HIGH_BASIS',basis_pct=basis*100,limit_pct=MAX_BASIS*100)
    if any(now-m.observed>MAX_AGE or m.observed-now>5 for m in (short,long)): return reject('STALE_FUNDING_DATA')
    if now>=event: return reject('TOO_LATE')
    if not any(not m.continuous and m.next_at==event and m.rate*sign>0 for m,sign in ((short,1),(long,-1))): return reject('NO_RECEIVING_EVENT')
    for m in (short,long):
        if not m.continuous and (not m.next_at or m.next_at<=now): return reject('UNKNOWN_FUNDING_TIME',market=m.key)
        if m.venue=='variational' and not rfq_ready(m): return reject('STALE_OR_MISSING_RFQ',market=m.key,rfq_issue=m.rfq_issue,rfq_age_s=round(now-m.rfq_at,1) if m.rfq_at else m.rfq_age_at_collection)
        if m.venue!='variational' and not m.step: return reject('UNVERIFIED_CONTRACT_SIZE',market=m.key,note=m.note)
    q=shared_qty(short,long)
    if not q: return reject('SIZE_MISMATCH',short_step=short.step,long_step=long.step,short_min_qty=short.min_qty,long_min_qty=long.min_qty,short_min_usd=short.min_usd,long_min_usd=long.min_usd)
    end=event+EXIT_DELAY
    fs=funding(short,'SHORT',now,end,q); fl=funding(long,'LONG',now,end,q)
    if fs is None or fl is None: return reject('UNKNOWN_FUNDING_SCHEDULE')
    if books is None:
        ns=q*short.mark; nl=q*long.mark; execution=0.; fees=2*(ns*short.fee+nl*long.fee); prices={}
    else:
        bs,bl=books.get(short.key),books.get(long.key)
        if not bs or not bl: return reject('BOOK_UNAVAILABLE',missing=[m.key for m,b in ((short,bs),(long,bl)) if not b])
        if any(now-b.observed>BOOK_MAX_AGE for b in (bs,bl)): return reject('STALE_BOOK')
        sb,sa,lb,la=vwap(bs.bids,q),vwap(bs.asks,q),vwap(bl.bids,q),vwap(bl.asks,q)
        if any(x is None for x in (sb,sa,lb,la)): return reject('LOW_LIQUIDITY',qty=q)
        ns=q*sb; nl=q*la
        if min(ns,nl)<NOTIONAL*.8 or max(ns,nl)>NOTIONAL*1.1 or ns<short.min_usd or nl<long.min_usd: return reject('SIZE_MISMATCH',short_notional=ns,long_notional=nl)
        execution=q*((sa-sb)+(la-lb)); fees=q*((sa+sb)*short.fee+(la+lb)*long.fee)
        prices={'short_entry':sb,'short_exit_snapshot':sa,'long_entry':la,'long_exit_snapshot':lb}
    total=ns+nl; reserve=total*RESERVE; net=fs+fl-fees-execution-reserve
    return {'asset':short.asset,'short':short.key,'long':long.key,'event':event,'exit_at':end,'qty':q,'short_notional':ns,'long_notional':nl,
            'short_funding':fs,'long_funding':fl,'income':max(fs,0)+max(fl,0),'expense':-min(fs,0)-min(fl,0),
            'fees':fees,'execution':execution,'reserve':reserve,'net_usd':net,'net_pct':net/total*100,'prices':prices,
            'short_rate':short.rate,'long_rate':long.rate,'short_next':short.next_at,'long_next':long.next_at,
            'indicative': short.venue=='variational' or long.venue=='variational', 'short_continuous':short.continuous,'long_continuous':long.continuous,'short_fee':short.fee,'long_fee':long.fee}


def passes(r): return r is not None and r['net_pct'] > MIN_NET*100+1e-10


def shortlist(markets,now):
    grouped={}
    for m in markets.values(): grouped.setdefault(m.asset,[]).append(m)
    watch={}
    # Gross upper bound ignores fees and uses absolute event rates; both moderate
    # opposite-sign payments can qualify, not only a single extreme rate.
    for asset,ms in grouped.items():
        if len({m.venue for m in ms})<2: continue
        bound=max((abs(a.rate)*((WINDOW+EXIT_DELAY)/3600 if a.continuous else 1)+abs(b.rate)*((WINDOW+EXIT_DELAY)/3600 if b.continuous else 1)
                   for a,b in combinations(ms,2) if a.venue!=b.venue),default=0)
        if bound>=(MIN_NET+RESERVE)*2*.8:
            watch[asset]={'observed':now,'gross_bound_pct_one_leg':bound*100,'markets':[asdict(m) for m in ms]}
    return grouped,watch


def parallel_update(items,fn,workers,errors):
    out={}
    if not items: return out
    with cf.ThreadPoolExecutor(max_workers=workers) as p:
        tasks={p.submit(fn,m):m.key for m in items}
        for f in cf.as_completed(tasks):
            try: out[tasks[f]]=f.result()
            except Exception as e: errors[tasks[f]]=f'{type(e).__name__}: {str(e)[:200]}'
    return out


def load_state(path):
    if not path.exists(): return {'version':1,'watch':{},'alerts':{}}
    s=json.loads(path.read_text(encoding='utf-8'))
    if s.get('version')!=1 or not isinstance(s.get('alerts'),dict): raise ValueError('Invalid funding state; restore previous version to avoid duplicate alerts')
    return s


def save_state(s,path):
    path.parent.mkdir(parents=True,exist_ok=True); tmp=path.with_suffix('.tmp'); tmp.write_text(json.dumps(s,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf-8'); tmp.replace(path)


def send(message,dry=False):
    if dry: LOG.info('DRY RUN: %s',message); return True
    token=os.getenv('TELEGRAM_BOT_TOKEN',''); chat=os.getenv('TELEGRAM_CHAT_ID','')
    if not token or not chat: LOG.error('Telegram secrets missing'); return False
    try:
        r=requests.post(f'https://api.telegram.org/bot{token}/sendMessage',json={'chat_id':chat,'text':message,'disable_web_page_preview':True},timeout=(4,8))
        if r.ok and r.json().get('ok') is True: return True
        LOG.error('Telegram delivery failed: HTTP %s',r.status_code)
    except Exception as e: LOG.error('Telegram delivery failed: %s (details withheld)',type(e).__name__)
    return False


def format_alert(r,alts,now):
    seconds=max(0,int(r['event']-now)); ts=lambda t:utc(t) if t else 'непрерывно / нет дискретной выплаты'
    def leg(side):
        return (f"{side.upper()} {r[side]} | ${r[side+'_notional']:.2f}\n"
                f"Ставка: {r[side+'_rate']*100:+.4f}%{'/час' if r[side+'_continuous'] else ' за выплату'} | {ts(r[side+'_next'])}\n"
                f"Ожидаемый фандинг: ${r[side+'_funding']:+.4f} | taker {r[side+'_fee']*100:.3f}%\n"
                f"{'Индикативная RFQ' if r[side].startswith('variational:') else 'VWAP'} входа: {r['prices'][side+'_entry']:.8g}")
    text=(f"{'🟡 FUNDING CHECK — РУЧНАЯ ПРОВЕРКА' if r.get('indicative') else '🟢 FUNDING CAPTURE'} | {r['asset']}\nДо выплаты: {seconds//60} мин {seconds%60:02d} сек\n"
          f"Целевая выплата: {utc(r['event'])}\n\n{leg('short')}\n\n{leg('long')}\n"
          f"Одинаковое количество: {r['qty']:.9g}\nСуммарный номинал: ${r['short_notional']+r['long_notional']:.2f}\n"
          f"Доход funding: +${r['income']:.4f}\nРасход funding: -${r['expense']:.4f}\n"
          f"4 комиссии: -${r['fees']:.4f}\nVWAP round trip: -${r['execution']:.4f}\nРезерв {RESERVE*100:.2f}%: -${r['reserve']:.4f}\n"
          f"EXPECTED NET: {r['net_pct']:+.4f}% | ${r['net_usd']:+.4f}\n"
          f"Плановый выход обеих ног: {utc(r['exit_at'])}\n"
          'Проверьте фактическое начисление перед закрытием. Это прогноз, не подтверждение сделки. Уведомления могут запаздывать (GitHub Actions).')
    if r.get('indicative'): text+='\n\nVariational: оценка по индикативной котировке $1000, не гарантия цены или доступного размера $100. Шаг и минимум ордера не подтверждены. Проверьте котировку обеих сторон, размер и пересчитайте NET вручную; без этого не входить.'
    if alts: text+='\n\nАльтернативы (не дополнительные позиции):\n'+'\n'.join(f"SHORT {x['short']} / LONG {x['long']} | NET {x['net_pct']:+.4f}%{' (ручная проверка RFQ)' if x.get('indicative') else ''}" for x in alts[:3])
    return text


class ScanHistory:
    def __init__(self, path, now):
        self.path=path; self.now=now; self.counts=Counter(); self.details=[]; self.dropped=0
        self.runs=[]
        if path.exists():
            try:
                self.runs=json.loads(path.read_text(encoding='utf-8'))['runs']
                if not isinstance(self.runs,list): raise ValueError('invalid runs')
            except (ValueError, KeyError, TypeError) as e:
                raise ValueError(f'Invalid history {path}; restore or rename it') from e
        self.previous=self.runs[-1]['timestamp'] if self.runs else None

    def record(self, reason, stage, sh=None, lo=None, event=None, route=None, **extra):
        self.counts[reason]+=1
        row={'reason':reason,'stage':stage,**extra}
        if sh is not None:
            row.update(asset=sh.asset,short=sh.key,short_rate_pct=round(sh.rate*100,8),short_next=sh.next_at,short_continuous=sh.continuous)
        if lo is not None:
            row.update(asset=lo.asset,long=lo.key,long_rate_pct=round(lo.rate*100,8),long_next=lo.next_at,long_continuous=lo.continuous)
        if event is not None: row.update(event_utc=utc(event),seconds_to_event=round(event-time.time(),1))
        if route is not None:
            row.update({k:round(route[k],8) for k in ('income','expense','fees','execution','reserve','net_usd','net_pct')})
            row['execution_estimated']=bool(route['prices'])
        # Prioritize actual in-window decisions over routine early/outside-watch observations.
        priority=0 if reason in ('TOO_EARLY','LOW_FUNDING','NO_HEDGE','NO_DISCRETE_EVENT') else 1
        if len(self.details)<HISTORY_DETAILS_PER_SCAN: self.details.append((priority,row))
        else:
            self.dropped+=1
            if priority:
                i=next((i for i,(p,_) in enumerate(self.details) if not p),None)
                if i is not None: self.details.pop(i); self.details.append((priority,row))

    def finish(self, health):
        run={'timestamp':self.now,'utc':utc(self.now),'seconds_since_previous_scan':round(self.now-self.previous,1) if self.previous is not None else None,
             'window_seconds':WINDOW,'min_entry_seconds':MIN_ENTRY,'counts':dict(self.counts),'details_omitted':self.dropped,'health':health,
             'details':[row for _,row in self.details]}
        self.runs=[r for r in self.runs if self.now-HISTORY_TTL<=r['timestamp']<=self.now]+[run]
        # Compact JSON, one scan per line. Keep counters even if older details need pruning.
        def encoded():
            return '{"version":1,"retention_hours":48,"runs":[\n'+',\n'.join(json.dumps(r,ensure_ascii=False,separators=(',',':'),allow_nan=False) for r in self.runs)+'\n]}\n'
        data=encoded()
        size=len(data.encode('utf-8'))
        if size>HISTORY_MAX_BYTES:
            def run_size(r): return len(json.dumps(r,ensure_ascii=False,separators=(',',':'),allow_nan=False).encode('utf-8'))
            for old in self.runs[:-1]:
                if old.get('details'):
                    before=run_size(old)
                    old['details_omitted']+=len(old['details']); old['details']=[]
                    size-=before-run_size(old)
                    if size<=HISTORY_MAX_BYTES: break
            data=encoded()
            # In unusually heavy use, discard oldest summaries too to enforce the cap.
            size=len(data.encode('utf-8'))
            while size>HISTORY_MAX_BYTES and len(self.runs)>1:
                size-=run_size(self.runs.pop(0))+2
            data=encoded()
        self.path.parent.mkdir(parents=True,exist_ok=True)
        tmp=self.path.with_suffix('.tmp'); tmp.write_text(data,encoding='utf-8'); tmp.replace(self.path)
        LOG.info('SKIP HISTORY %s counts=%s details_omitted=%d',self.path,dict(self.counts),self.dropped)


def evaluate_logged(history, stage, sh, lo, event, now, books=None, errors=None, budget_keys=None):
    why={}; r=evaluate(sh,lo,event,now,books,why)
    if r is None:
        reason=why.pop('reason')
        if reason=='BOOK_UNAVAILABLE':
            missing=why.get('missing',[]); failed={k:errors[k] for k in missing if errors and k in errors}
            if failed: reason='BOOK_ERROR'; why['errors']=failed
            elif budget_keys and any(k in budget_keys for k in missing): reason='BOOK_BUDGET_LIMIT'
        history.record(reason,stage,sh,lo,event,**why)
    elif not passes(r): history.record('LOW_NET',stage,sh,lo,event,route=r)
    return r


def scan(dry=False,path=STATE):
    s=load_state(path); history=ScanHistory(path.with_name('funding_history.json'),time.time()); markets,health=collect()
    if dry: diagnostic_books(markets)
    now=time.time(); grouped,watch=shortlist(markets,now)
    alerts=s['alerts']; errors={}; active=[x for x in alerts.values() if x['status']=='sent']
    previous={asset for asset, cached in s.get('watch',{}).items() if now-cached.get('observed',0)<=900}
    wanted=set(watch)|previous|{x['route']['asset'] for x in active}
    # Bounded candidate-only per-symbol schedule requests. Prioritize strongest
    # funding anomalies, plus all active alert legs.
    active_keys={k for x in active for k in (x['route']['short'],x['route']['long'])}
    unresolved=[m for m in markets.values() if m.asset in wanted and (m.venue=='mexc' or (m.venue=='bitget' and not m.next_at))]
    unresolved.sort(key=lambda m:(m.key not in active_keys,-watch.get(m.asset,{}).get('gross_bound_pct_one_leg',0),m.key))
    selected=unresolved[:32]; refreshed=parallel_update(selected,refresh_schedule,4,errors); markets.update(refreshed)
    now=time.time(); grouped,watch=shortlist(markets,now)
    # A previous cached event that fell wholly between two observed scans.
    if history.previous is not None:
        missed=set()
        for asset,cached in s.get('watch',{}).items():
            for m in cached.get('markets',[]):
                ev=m.get('next_at')
                if ev and history.previous<ev-WINDOW and history.now>ev-MIN_ENTRY and (asset,ev) not in missed:
                    missed.add((asset,ev)); history.record('WINDOW_MISSED_BETWEEN_SCANS','schedule',event=ev,asset=asset)
    s['watch']=watch
    for asset,ms in grouped.items():
        if asset in watch: continue
        # Aggregate non-anomalous assets; detail only unmatched strong markets.
        if len({m.venue for m in ms})<2:
            for m in ms:
                if abs(m.rate)*((WINDOW+EXIT_DELAY)/3600 if m.continuous else 1)>=(MIN_NET+RESERVE)*2*.8:
                    history.record('NO_HEDGE','watchlist',asset=asset,market=m.key,funding_pct=m.rate*100)
        else: history.counts['LOW_FUNDING']+=1
    for k,a in list(alerts.items()):
        if a['status']!='sent' and now-a['route']['exit_at']>7*86400: del alerts[k]
    # Exit first. Do not infer settlement actually happened or trade was opened.
    for a in active:
        r=a['route']
        if now>=r['exit_at']:
            delay=int(now-r['exit_at']); msg=(f"🔵 FUNDING EXIT | {r['asset']}\nSHORT {r['short']} / LONG {r['long']}\n"
                   f"Плановый выход: {utc(r['exit_at'])}\nУведомление спустя {delay} сек. Если позиции открыты, проверьте начисление и закройте обе ноги. Фактическая выплата не подтверждена.")
            if send(msg,dry): a['status']='exit'; a['updated']=now; save_state(s,path); history.record('EXIT_SENT','active',asset=r['asset'],event=r['event'])
            else: history.record('TELEGRAM_ERROR','exit',asset=r['asset'],event=r['event'])
    # Active signal monitoring must get priority over new opportunities.
    candidates=[]
    for asset in sorted(watch):
        for a,b in combinations(grouped[asset],2):
            if a.venue==b.venue: continue
            for sh,lo in ((a,b),(b,a)):
                events={m.next_at for m,sign in ((sh,1),(lo,-1)) if m.next_at is not None and not m.continuous and m.rate*sign>0}
                if not events:
                    history.record('UNKNOWN_FUNDING_TIME' if any(not m.continuous and not m.next_at for m in (sh,lo)) else 'NO_DISCRETE_EVENT','schedule',sh,lo); continue
                for event in sorted(events):
                    if event-now>WINDOW: history.record('TOO_EARLY','schedule',sh,lo,event); continue
                    if event-now<MIN_ENTRY: history.record('TOO_LATE','schedule',sh,lo,event); continue
                    r=evaluate_logged(history,'preliminary',sh,lo,event,now)
                    if passes(r): candidates.append(r)
    candidates.sort(key=lambda r:(-r['net_pct'],r['event'],r['short'],r['long']))
    book_keys=[]
    for a in active:
        if a['status']=='sent' and now<a['route']['event']:
            book_keys.extend((a['route']['short'],a['route']['long']))
    for r in candidates: book_keys.extend((r['short'],r['long']))
    unique=list(dict.fromkeys(k for k in book_keys if k in markets and (markets[k].step or rfq_ready(markets[k]))))
    # Refresh funding quote for candidate markets by collecting fresh venue bulk
    # snapshots once more only when needed would violate one scan; instead enforce
    # snapshot age and reject expired quotes at time of notification.
    books=parallel_update([markets[k] for k in unique[:MAX_BOOKS]],get_book,5,errors)
    now=time.time()
    for a in active:
        if a['status']!='sent': continue
        old=a['route']; sh=markets.get(old['short']); lo=markets.get(old['long'])
        if now>=old['event']: continue  # never cancel based on post-settlement new rate
        if not sh or not lo or any(now-m.observed>MAX_AGE for m in (sh,lo)) or any(not m.continuous and not m.next_at for m in (sh,lo)):
            LOG.warning('Active signal %s cannot be revalidated; missing funding data',old['asset']); history.record('ACTIVE_FUNDING_UNAVAILABLE','active',asset=old['asset'],event=old['event']); continue
        if any(m.venue=='variational' and not rfq_ready(m) for m in (sh,lo)):
            # Missing indicative RFQ does not establish a lower NET. Notify in
            # logs only; retain original planned exit and avoid false CANCEL.
            LOG.warning('Active signal %s cannot be revalidated; stale/missing Variational RFQ',old['asset']); history.record('STALE_OR_MISSING_RFQ','active',sh,lo,old['event']); continue
        optimistic=evaluate(sh,lo,old['event'],now)
        # If rates already fail without execution costs, cancel even if depth is missing.
        # Otherwise unavailable books are uncertainty, not proof of a loss.
        if passes(optimistic) and (sh.key not in books or lo.key not in books):
            LOG.warning('Active signal %s cannot be revalidated; missing book',old['asset']); history.record('BOOK_UNAVAILABLE','active',sh,lo,old['event']); continue
        current=evaluate(sh,lo,old['event'],now,books) if passes(optimistic) else optimistic
        if not passes(current):
            msg=f"🟠 FUNDING CANCEL | {old['asset']}\nSHORT {old['short']} / LONG {old['long']}\n"+(f"Новый NET: {current['net_pct']:+.4f}%" if current else 'Условия начисления/исполнения изменились или не подтверждены.')+'\nНе открывать. Если уже вошли — проверьте обе ноги и оцените безопасный выход.'
            if send(msg,dry): a['status']='cancel'; a['updated']=now; save_state(s,path); history.record('CANCEL_SENT','active',sh,lo,old['event'],route=current)
            else: history.record('TELEGRAM_ERROR','cancel',sh,lo,old['event'])
    ranked={}
    for old in candidates:
        sh,lo=markets[old['short']],markets[old['long']]; now=time.time()
        if not MIN_ENTRY<=old['event']-now<=WINDOW:
            history.record('TOO_LATE' if old['event']-now<MIN_ENTRY else 'TOO_EARLY','books',sh,lo,old['event']); continue
        r=evaluate_logged(history,'books',sh,lo,old['event'],now,books,errors,set(unique[MAX_BOOKS:]))
        if passes(r): ranked.setdefault((r['asset'],r['event']),[]).append(r)
    # One main alert per asset/event. Do not send a second overlapping exposure
    # for the same asset. Alternatives are only competing routes for that event.
    busy={a['route']['asset'] for a in alerts.values() if a['status']=='sent'}
    sent=0
    for (asset,event),rs in sorted(ranked.items(),key=lambda x:-max(r['net_pct'] for r in x[1])):
        key=f'{asset}:{event}'
        if key in alerts or asset in busy:
            for x in rs: history.record('DUPLICATE' if key in alerts else 'ASSET_BUSY','delivery',markets[x['short']],markets[x['long']],event,route=x)
            continue
        rs.sort(key=lambda r:(bool(r.get('indicative')),-r['net_pct'])); r=rs[0]; now=time.time()
        if not MIN_ENTRY<=event-now<=WINDOW:
            history.record('TOO_LATE' if event-now<MIN_ENTRY else 'TOO_EARLY','delivery',markets[r['short']],markets[r['long']],event,route=r); continue
        # Re-evaluate immediately before sending, including freshness / continuous expense.
        r=evaluate_logged(history,'delivery',markets[r['short']],markets[r['long']],event,now,books,errors,set(unique[MAX_BOOKS:]))
        if not passes(r): continue
        if send(format_alert(r,rs[1:],now),dry):
            alerts[key]={'status':'sent','route':r,'updated':now}; busy.add(asset); sent+=1; save_state(s,path)
            history.record('SIGNAL_SENT','delivery',markets[r['short']],markets[r['long']],event,route=r)
            for alt in rs[1:]: history.record('ALTERNATIVE','delivery',markets[alt['short']],markets[alt['long']],event,route=alt)
        else: history.record('TELEGRAM_ERROR','delivery',markets[r['short']],markets[r['long']],event,route=r)
    s['updated']=time.time(); s['health']={'venues':health,'candidate_errors':errors,'watch_assets':len(watch),'preliminary_routes':len(candidates),'book_count':len(books),'new_alerts':sent,'schedule_requests_skipped':max(0,len(unresolved)-len(selected)),'book_requests_skipped':max(0,len(unique)-MAX_BOOKS)}
    history.finish(s['health']); save_state(s,path); LOG.info('SCAN SUMMARY %s',json.dumps(s['health'],ensure_ascii=False))
    if not markets: raise RuntimeError('No venues returned usable market data; inspect logs')
    return s


def self_test():
    # Deterministic fixtures, no API requests, no Telegram and no production state.
    import tempfile
    t=1_800_000_000; ev=t+240
    def mk(v,rate,nxt,continuous=False): return Market(v,v+'-TEST','TEST',rate,nxt,None if continuous else 3600,1.,.01,0,0,FEES[v],t,continuous)
    s=mk('bybit',.008,ev); l=mk('bitget',.005,ev+14400)
    books={m.key:Book(((1.,1000.),),((1.,1000.),),t) for m in (s,l)}
    r=evaluate(s,l,ev,t,books); assert passes(r) and abs(r['net_usd']-.37)<1e-9 and abs(r['net_pct']-.185)<1e-9, r
    r=evaluate(s,replace(l,rate=.001,next_at=ev),ev,t); assert abs(r['long_funding']+.1)<1e-9 and passes(r)
    r=evaluate(s,replace(l,rate=-.005,next_at=ev),ev,t); assert abs(r['income']-1.3)<1e-9 and passes(r)
    r=evaluate(s,mk('reya',.006,None,True),ev,t); assert abs(r['long_funding']+.045)<1e-9
    assert evaluate(s,replace(l,next_at=None),ev,t) is None
    assert evaluate(s,replace(l,step=None),ev,t) is None
    assert evaluate(s,replace(l,observed=t-91),ev,t) is None
    assert not passes(evaluate(replace(s,rate=.004),l,ev,t))
    assert not passes({'net_pct':MIN_NET*100}) and passes({'net_pct':MIN_NET*100+.00001})
    assert evaluate(s,l,ev,t,{s.key:books[s.key],l.key:Book(((1.,1.),),((1.,1.),),t)}) is None
    assert abs(shared_qty(replace(s,step=.03),replace(l,step=.02))-99.96)<1e-8
    assert asset_of('1000PEPEUSDT')=='1000PEPE' and asset_of('PEPEUSDT')=='PEPE'
    assert funding(replace(l,next_at=ev+20),'LONG',t,ev+30,100)==-.5
    assert funding(replace(l,next_at=ev+31),'LONG',t,ev+30,100)==0
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'state.json'; x=load_state(p); x['alerts']['TEST:1']={'status':'sent','route':r}; save_state(x,p); assert load_state(p)==x
    # State lifecycle with simulated live responses, across separate scans.
    from unittest.mock import patch
    assert set(ADAPTERS)=={'hyperliquid','variational','lighter','aster','reya'}
    with patch(__name__+'.lighter_ws',side_effect=RuntimeError('test WS error')), patch(__name__+'.http',side_effect=[
        {'order_book_details':[{'market_id':7,'symbol':'TEST','status':'active','market_type':'perp','mark_price':'1','size_decimals':2}]},
        {'funding_rates':[{'market_id':7,'exchange':'lighter','rate':.04},{'market_id':7,'exchange':'binance','rate':.20}]}]):
        fallback=lighter(); assert len(fallback)==1 and fallback[0].step is None and abs(fallback[0].rate-.005)<1e-12
        assert shared_qty(s,fallback[0]) is None
    from unittest.mock import Mock
    fake_ws=Mock()
    fake_ws.recv.return_value=json.dumps({'type':'subscribed/market_stats','market_stats':{'7':{'market_id':7,'current_funding_rate':'0.5','funding_timestamp':(t-120)*1000,'mark_price':'1'}}})
    with patch('websocket.create_connection',return_value=fake_ws) as connect, patch(__name__+'.http',return_value={'order_book_details':[{'market_id':7,'symbol':'TEST','status':'active','market_type':'perp','mark_price':'1','size_decimals':2,'min_base_amount':'0.01','min_quote_amount':'10'}]}), patch(__name__+'.time.time',return_value=t):
        live=lighter_ws(); assert len(live)==1 and live[0].step==.01 and abs(live[0].rate-.005)<1e-12 and live[0].next_at==t-120+3600
        assert connect.call_args.args[0].endswith('?readonly=true') and fake_ws.close.called
    reya_fixture={'symbol':'BTCRUSDPERP','fundingRate':'0.12','markPrice':'50000','updatedAt':t*1000,'pricesUpdatedAt':t*1000,'status':'TRADING'}
    reya_mock=Mock()
    reya_mock.recv.side_effect=[json.dumps({'type':'subscribed','channel':'/v2/perpMarkets/summary','contents':{}}),json.dumps({'type':'channel_data','channel':'/v2/perpMarkets/summary','data':[reya_fixture]})]
    with patch('websocket.create_connection',return_value=reya_mock), patch(__name__+'.http',side_effect=requests.HTTPError('403 fixture')), patch(__name__+'.time.time',return_value=t):
        rws=reya(); assert len(rws)==1 and rws[0].continuous and rws[0].step is None and rws[0].asset=='BTC' and abs(rws[0].rate-.0012)<1e-12
        assert reya_mock.close.called and json.loads(reya_mock.send.call_args.args[0])['channel']=='/v2/perpMarkets/summary'
        assert reya_rows([dict(reya_fixture,updatedAt=(t-100)*1000)],'TEST')==[]
    # Current schemas: Variational interval rate and RFQ age; Reya actual CLOB and tier.
    vf={'ticker':'TEST-PERP','contract_type':'perpetual','mark_price':'1','funding':{'next':{'interval_rate':'.008'},'last':{'interval_rate':'.001'},'interval_seconds':3600,'next_timestamp':ev},'quotes':{'updated_at':t,'size_1k':{'bid':'.9999','ask':'1.0001'}}}
    with patch(__name__+'.time.time',return_value=t), patch(__name__+'.http',return_value={'listings':[vf,dict(vf,contract_type='swap')]}):
        vm=variational(); assert len(vm)==1 and vm[0].rate==.008 and vm[0].interval==3600 and vm[0].step is None
        vb=get_book(vm[0]); assert vb.indicative and shared_qty(vm[0],l)==100
        vr=evaluate(vm[0],l,ev,t,{vm[0].key:vb,l.key:books[l.key]}); assert passes(vr) and vr['indicative'] and 'РУЧНАЯ ПРОВЕРКА' in format_alert(vr,[],t)
        assert not rfq_ready(replace(vm[0],rfq_at=t-31))
        assert shared_qty(replace(vm[0],rfq_at=t-31),l) is None
    with patch(__name__+'.time.time',return_value=t), patch(__name__+'.http',return_value={'listings':[dict(vf,quotes=dict(vf['quotes'],updated_at=t-120))]}):
        stale_vm=variational()[0]; assert not rfq_ready(stale_vm) and stale_vm.next_at==ev
    diag=access_diagnostic(403,{'CF-Ray':'abc123','Server':'cloudflare','Set-Cookie':'SECRET'},b'Access denied: Error 1020 Cloudflare')
    assert 'cloudflare_1020_possible' in diag['markers'] and 'set-cookie' not in diag['headers'] and 'SECRET' not in str(diag)
    import websocket
    with patch('websocket.create_connection',side_effect=websocket.WebSocketBadStatusException('test',403,resp_headers={'server':'cloudflare'},resp_body=b'Forbidden')):
        try: reya_ws_observation()
        except RuntimeError as e: assert '403' in str(e)
        else: raise AssertionError('Reya 403 accepted')
    definition={'symbol':'BTCRUSDPERP','status':'TRADING','qtyStepSize':'0.0001','minOrderQty':'0.0001','oiCap':'100','marketId':1}
    with patch(__name__+'.time.time',return_value=t), patch(__name__+'.http',side_effect=[[definition],[{'tierType':'REGULAR','tierId':0,'takerFee':'0.0004'}],{'symbol':'BTCRUSDPERP','type':'SNAPSHOT','updatedAt':t*1000,'bids':[{'px':'49999','qty':'1'}],'asks':[{'px':'50001','qty':'1'}]}]):
        rm=reya_enrich(reya_rows([reya_fixture],'REST'))[0]; assert rm.step==.0001 and rm.fee==.0004 and rm.continuous
        rb=get_book(rm); assert rb.bids==((49999.,1.),) and not rb.indicative
    with patch(__name__+'.time.time',return_value=t), patch(__name__+'.http',return_value={'symbol':'BTCRUSDPERP','type':'SNAPSHOT','updatedAt':(t-31)*1000,'bids':[],'asks':[]}):
        try: get_book(rm)
        except ValueError: pass
        else: raise AssertionError('stale Reya depth accepted')
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'state.json'; msgs=[]
        def run(at,short=s,long=l):
            ms={m.key:replace(m,observed=at) for m in (short,long)}
            with patch(__name__+'.collect',return_value=(ms,{})), patch(__name__+'.get_book',side_effect=lambda m:Book(((1.,1000.),),((1.,1000.),),at)), patch(__name__+'.time.time',return_value=at), patch(__name__+'.send',side_effect=lambda message,dry:msgs.append(message) or True):
                return scan(True,p)
        run(t); run(t+30); assert len(msgs)==1, msgs
        run(t+60,replace(s,rate=.001)); assert len(msgs)==2 and 'CANCEL' in msgs[-1]
        run(t+70); assert len(msgs)==2
        p.unlink(); run(t); run(ev+31); assert 'EXIT' in msgs[-1]
        assert len(msgs)==4
    # V1.6: timing boundaries, history reasons and retention, no live requests.
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'state.json'; hp=p.with_name('funding_history.json'); msgs=[]
        def fixture_scan(at, delay, rate=.008, stale=False, book_error=False, telegram_ok=True):
            sh=replace(s,next_at=at+delay,rate=rate,observed=at)
            lo=replace(l,next_at=at+14400,observed=at)
            if stale: sh=replace(sh,venue='variational',step=None,rfq_issue='older_than_30s',rfq_age_at_collection=42.)
            ms={m.key:m for m in (sh,lo)}
            def book(m):
                if book_error: raise RuntimeError('fixture depth failed')
                return Book(((1.,1000.),),((1.,1000.),),at)
            with patch(__name__+'.collect',return_value=(ms,{})), patch(__name__+'.get_book',side_effect=book), patch(__name__+'.time.time',return_value=at), patch(__name__+'.send',side_effect=lambda msg,dry: msgs.append(msg) or telegram_ok):
                scan(False,p)
            return json.loads(hp.read_text())['runs'][-1]
        assert WINDOW==600 and MIN_ENTRY==60
        assert fixture_scan(t,601)['counts']['TOO_EARLY']>=1
        h=fixture_scan(t+100,600); assert h['counts']['SIGNAL_SENT']==1 and h['seconds_since_previous_scan']==100
        assert h['details'][-1]['net_pct']>.1
        p.unlink()
        assert fixture_scan(t+200,59)['counts']['TOO_LATE']>=1
        assert fixture_scan(t+300,300,stale=True)['counts']['STALE_OR_MISSING_RFQ']>=1
        assert fixture_scan(t+400,300,book_error=True)['counts']['BOOK_ERROR']>=1
        assert fixture_scan(t+500,300,telegram_ok=False)['counts']['TELEGRAM_ERROR']>=1
        assert fixture_scan(t+600,300,rate=.004)['counts']['LOW_NET']>=1
        assert len(json.loads(hp.read_text())['runs'])==7
        assert fixture_scan(t+HISTORY_TTL+1000,59)['counts']['TOO_LATE']>=1
        assert len(json.loads(hp.read_text())['runs'])==1
    print('SELF-TEST OK: funding scenarios, threshold, depth, sizing, stale data, state, dedup/cancel/exit, 10-minute window, history reasons and retention')


def main():
    if not (math.isfinite(NOTIONAL) and NOTIONAL>0 and math.isfinite(MIN_NET) and MIN_NET>=0 and math.isfinite(RESERVE) and RESERVE>=0 and MAX_BOOKS>0): raise ValueError('Invalid Funding Capture config')
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--self-test',action='store_true'); p.add_argument('--dry-run',action='store_true',help='live public scan without Telegram; uses isolated state'); p.add_argument('--test-telegram',action='store_true',help='send a harmless Telegram configuration check'); args=p.parse_args()
    logging.basicConfig(level=logging.INFO,format='%(asctime)s %(levelname)s %(message)s')
    if args.self_test: self_test(); return
    if args.test_telegram:
        if not send('Funding Capture V1: тест Telegram. Это не торговый сигнал.'): raise RuntimeError('Telegram test failed')
        return
    if args.dry_run:
        import tempfile
        with tempfile.TemporaryDirectory() as d: scan(True,Path(d)/'state.json')
    else: scan()

if __name__=='__main__': main()
