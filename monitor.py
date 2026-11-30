#!/usr/bin/env python3
"""Funding Capture V1.2 (five venues): read-only, one scan per invocation. No order placement.
All rates and fee rates are fractions; all timestamps are UTC Unix seconds.
Unknown data fails closed. No old Git history or paper-trading dependency.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
from dataclasses import dataclass, asdict, replace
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
WINDOW = 300
MIN_ENTRY = 60
EXIT_DELAY = 30
MAX_AGE = 90
BOOK_MAX_AGE = 30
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
    v='variational'; out=[]
    for r in rows(http(v,'/metadata/v2/stats'),'listings'):
        f=r.get('funding') or {}; last=f.get('last') or {}; current=f.get('current') or {}; rate=current.get('interval_rate')
        if rate is None: rate=last.get('interval_rate')  # diagnostic only; not eligible without verified firm quote
        nxt=f.get('next_timestamp') or current.get('next_timestamp') or last.get('next_timestamp')
        i=pos(r.get('funding_interval_s') or f.get('interval_s'))
        out.append(market(v,r.get('ticker'),rate,nxt,i,r.get('mark_price'),None,note='WATCH ONLY: RFQ firm execution/size not publicly verified'))
    return out


def reya():
    v='reya'; out=[]
    for r in rows(http(v,'/perpMarkets/summary'),'perpMarkets','markets','data'):
        rate=num(r.get('fundingRate')); sym=r.get('symbol')
        if rate is None or not sym: continue
        out.append(market(v,sym,rate/100,None,None,r.get('markPrice') or r.get('oraclePrice'),None,continuous=True,
                          note='WATCH ONLY: V2 settlement and public executable depth not verified'))
    return out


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
                if v in ('variational','reya'): health[v]['mode']='WATCH_ONLY: no verified executable public depth'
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
    if v=='edgex':
        r=http(v,'/api/v2/public/quote/getDepth',{'contractId':m.market_id,'level':15})['data'][0]; return r['bids'],r['asks'],1.
    raise ValueError('No verified executable public depth')


def levels(raw, factor):
    out=[]
    for x in raw:
        if isinstance(x,dict): p=pos(x.get('price',x.get('px'))); q=pos(x.get('remaining_base_amount',x.get('size',x.get('sz'))))
        elif isinstance(x,(list,tuple)) and len(x)>=2: p,q=pos(x[0]),pos(x[1])
        else: continue
        if p and q: out.append((p,q*factor))
    return out


@dataclass(frozen=True)
class Book:
    bids: tuple
    asks: tuple
    observed: float


def get_book(m):
    b,a,f=raw_book(m); bids=tuple(sorted(levels(b,f),reverse=True)); asks=tuple(sorted(levels(a,f)))
    if not bids or not asks or bids[0][0]>asks[0][0]: raise ValueError('empty/crossed book')
    return Book(bids,asks,time.time())


def vwap(ls,q):
    remain=q; cost=0.
    for price,size in ls:
        take=min(remain,size); cost+=take*price; remain-=take
        if remain<=q*1e-10: return cost/q
    return None


def shared_qty(a,b):
    if not a.step or not b.step: return None
    # Exact common multiple of decimal quantity steps; round down so both
    # notionals stay near $100, with no residual delta from lot rounding.
    x,y=D(str(a.step)),D(str(b.step)); scale=10**max(0,-x.as_tuple().exponent,-y.as_tuple().exponent)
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
    # A missing interval is acceptable for a single payment in a <=330-second
    # window; Aster's documented funding cadence is >=1h. Other unknowns fail.
    if m.interval is None and m.venue!='aster': return None
    if m.interval is not None and m.interval<60: return None
    count=1 if not m.interval else 1+(exit_at-m.next_at)//m.interval
    return sign*m.rate*q*m.mark*count


def evaluate(short,long,event,now,books=None):
    if short.venue==long.venue or short.asset!=long.asset or abs(short.mark/long.mark-1)>MAX_BASIS: return None
    if any(now-m.observed>MAX_AGE or m.observed-now>5 for m in (short,long)): return None
    q=shared_qty(short,long)
    if not q: return None
    end=event+EXIT_DELAY
    if now>=event: return None
    # The event must be a receiving discrete leg, not a purely continuous forecast.
    if not any(not m.continuous and m.next_at==event and m.rate*s>0 for m,s in ((short,1),(long,-1))): return None
    # If the other leg settles in the 30s after target, its payment is included.
    fs=funding(short,'SHORT',now,end,q); fl=funding(long,'LONG',now,end,q)
    if fs is None or fl is None: return None
    if books is None:
        ns=q*short.mark; nl=q*long.mark; execution=0.; fees=2*(ns*short.fee+nl*long.fee); prices={}
    else:
        bs,bl=books.get(short.key),books.get(long.key)
        if not bs or not bl or any(now-b.observed>BOOK_MAX_AGE for b in (bs,bl)): return None
        sb,sa,lb,la=vwap(bs.bids,q),vwap(bs.asks,q),vwap(bl.bids,q),vwap(bl.asks,q)
        if any(x is None for x in (sb,sa,lb,la)): return None
        ns=q*sb; nl=q*la
        if min(ns,nl)<NOTIONAL*.8 or max(ns,nl)>NOTIONAL*1.1 or ns<short.min_usd or nl<long.min_usd: return None
        execution=q*((sa-sb)+(la-lb)); fees=q*((sa+sb)*short.fee+(la+lb)*long.fee)
        prices={'short_entry':sb,'short_exit_snapshot':sa,'long_entry':la,'long_exit_snapshot':lb}
    total=ns+nl; reserve=total*RESERVE; net=fs+fl-fees-execution-reserve
    return {'asset':short.asset,'short':short.key,'long':long.key,'event':event,'exit_at':end,'qty':q,'short_notional':ns,'long_notional':nl,
            'short_funding':fs,'long_funding':fl,'income':max(fs,0)+max(fl,0),'expense':-min(fs,0)-min(fl,0),
            'fees':fees,'execution':execution,'reserve':reserve,'net_usd':net,'net_pct':net/total*100,'prices':prices,
            'short_rate':short.rate,'long_rate':long.rate,'short_next':short.next_at,'long_next':long.next_at,
            'short_continuous':short.continuous,'long_continuous':long.continuous,'short_fee':short.fee,'long_fee':long.fee}


def passes(r): return r is not None and r['net_pct'] > MIN_NET*100+1e-10


def shortlist(markets,now):
    grouped={}
    for m in markets.values(): grouped.setdefault(m.asset,[]).append(m)
    watch={}
    # Gross upper bound ignores fees and uses absolute event rates; both moderate
    # opposite-sign payments can qualify, not only a single extreme rate.
    for asset,ms in grouped.items():
        if len({m.venue for m in ms})<2: continue
        bound=max((abs(a.rate)*(330/3600 if a.continuous else 1)+abs(b.rate)*(330/3600 if b.continuous else 1)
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
                f"VWAP входа: {r['prices'][side+'_entry']:.8g}")
    text=(f"🟢 FUNDING CAPTURE | {r['asset']}\nДо выплаты: {seconds//60} мин {seconds%60:02d} сек\n"
          f"Целевая выплата: {utc(r['event'])}\n\n{leg('short')}\n\n{leg('long')}\n"
          f"Одинаковое количество: {r['qty']:.9g}\nСуммарный номинал: ${r['short_notional']+r['long_notional']:.2f}\n"
          f"Доход funding: +${r['income']:.4f}\nРасход funding: -${r['expense']:.4f}\n"
          f"4 комиссии: -${r['fees']:.4f}\nVWAP round trip: -${r['execution']:.4f}\nРезерв {RESERVE*100:.2f}%: -${r['reserve']:.4f}\n"
          f"EXPECTED NET: {r['net_pct']:+.4f}% | ${r['net_usd']:+.4f}\n"
          f"Плановый выход обеих ног: {utc(r['exit_at'])}\n"
          'Проверьте фактическое начисление перед закрытием. Это прогноз, не подтверждение сделки. Уведомления могут запаздывать (GitHub Actions).')
    if alts: text+='\n\nАльтернативы (не дополнительные позиции):\n'+'\n'.join(f"SHORT {x['short']} / LONG {x['long']} | NET {x['net_pct']:+.4f}%" for x in alts[:3])
    return text


def scan(dry=False,path=STATE):
    s=load_state(path); markets,health=collect(); now=time.time(); grouped,watch=shortlist(markets,now)
    alerts=s['alerts']; errors={}; active=[x for x in alerts.values() if x['status']=='sent']
    previous={asset for asset, cached in s.get('watch',{}).items() if now-cached.get('observed',0)<=900}
    wanted=set(watch)|previous|{x['route']['asset'] for x in active}
    # Bounded candidate-only per-symbol schedule requests. Prioritize strongest
    # funding anomalies, plus all active alert legs.
    active_keys={k for x in active for k in (x['route']['short'],x['route']['long'])}
    unresolved=[m for m in markets.values() if m.asset in wanted and (m.venue=='mexc' or (m.venue=='bitget' and not m.next_at))]
    unresolved.sort(key=lambda m:(m.key not in active_keys,-watch.get(m.asset,{}).get('gross_bound_pct_one_leg',0),m.key))
    selected=unresolved[:32]; refreshed=parallel_update(selected,refresh_schedule,4,errors); markets.update(refreshed)
    now=time.time(); grouped,watch=shortlist(markets,now); s['watch']=watch
    for k,a in list(alerts.items()):
        if a['status']!='sent' and now-a['route']['exit_at']>7*86400: del alerts[k]
    # Exit first. Do not infer settlement actually happened or trade was opened.
    for a in active:
        r=a['route']
        if now>=r['exit_at']:
            delay=int(now-r['exit_at']); msg=(f"🔵 FUNDING EXIT | {r['asset']}\nSHORT {r['short']} / LONG {r['long']}\n"
                   f"Плановый выход: {utc(r['exit_at'])}\nУведомление спустя {delay} сек. Если позиции открыты, проверьте начисление и закройте обе ноги. Фактическая выплата не подтверждена.")
            if send(msg,dry): a['status']='exit'; a['updated']=now; save_state(s,path)
    # Active signal monitoring must get priority over new opportunities.
    candidates=[]
    for asset in watch:
        for a,b in combinations(grouped[asset],2):
            for sh,lo in ((a,b),(b,a)):
                for event in {m.next_at for m in (sh,lo) if m.next_at is not None and not m.continuous}:
                    if MIN_ENTRY<=event-now<=WINDOW:
                        r=evaluate(sh,lo,event,now)
                        if passes(r): candidates.append(r)
    candidates.sort(key=lambda r:(-r['net_pct'],r['event'],r['short'],r['long']))
    book_keys=[]
    for a in active:
        if a['status']=='sent' and now<a['route']['event']:
            book_keys.extend((a['route']['short'],a['route']['long']))
    for r in candidates: book_keys.extend((r['short'],r['long']))
    unique=list(dict.fromkeys(k for k in book_keys if k in markets and markets[k].step))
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
            LOG.warning('Active signal %s cannot be revalidated; missing funding data',old['asset']); continue
        optimistic=evaluate(sh,lo,old['event'],now)
        # If rates already fail without execution costs, cancel even if depth is missing.
        # Otherwise unavailable books are uncertainty, not proof of a loss.
        if passes(optimistic) and (sh.key not in books or lo.key not in books):
            LOG.warning('Active signal %s cannot be revalidated; missing book',old['asset']); continue
        current=evaluate(sh,lo,old['event'],now,books) if passes(optimistic) else optimistic
        if not passes(current):
            msg=f"🟠 FUNDING CANCEL | {old['asset']}\nSHORT {old['short']} / LONG {old['long']}\n"+(f"Новый NET: {current['net_pct']:+.4f}%" if current else 'Условия начисления/исполнения изменились или не подтверждены.')+'\nНе открывать. Если уже вошли — проверьте обе ноги и оцените безопасный выход.'
            if send(msg,dry): a['status']='cancel'; a['updated']=now; save_state(s,path)
    ranked={}
    for old in candidates:
        sh,lo=markets[old['short']],markets[old['long']]; now=time.time()
        if not MIN_ENTRY<=old['event']-now<=WINDOW: continue
        r=evaluate(sh,lo,old['event'],now,books)
        if passes(r): ranked.setdefault((r['asset'],r['event']),[]).append(r)
    # One main alert per asset/event. Do not send a second overlapping exposure
    # for the same asset. Alternatives are only competing routes for that event.
    busy={a['route']['asset'] for a in alerts.values() if a['status']=='sent'}
    sent=0
    for (asset,event),rs in sorted(ranked.items(),key=lambda x:-max(r['net_pct'] for r in x[1])):
        key=f'{asset}:{event}'
        if key in alerts or asset in busy: continue
        rs.sort(key=lambda r:-r['net_pct']); r=rs[0]; now=time.time()
        if not MIN_ENTRY<=event-now<=WINDOW: continue
        # Re-evaluate immediately before sending, including freshness / continuous expense.
        r=evaluate(markets[r['short']],markets[r['long']],event,now,books)
        if not passes(r): continue
        if send(format_alert(r,rs[1:],now),dry):
            alerts[key]={'status':'sent','route':r,'updated':now}; busy.add(asset); sent+=1; save_state(s,path)
    s['updated']=time.time(); s['health']={'venues':health,'candidate_errors':errors,'watch_assets':len(watch),'preliminary_routes':len(candidates),'book_count':len(books),'new_alerts':sent,'schedule_requests_skipped':max(0,len(unresolved)-len(selected)),'book_requests_skipped':max(0,len(unique)-MAX_BOOKS)}
    save_state(s,path); LOG.info('SCAN SUMMARY %s',json.dumps(s['health'],ensure_ascii=False))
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
    assert not passes({'net_pct':.1}) and passes({'net_pct':.10001})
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
    print('SELF-TEST OK: funding scenarios, threshold, depth, sizing, stale data, state, dedup/cancel/exit')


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
