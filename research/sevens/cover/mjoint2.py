"""Mask solver with lookahead and two tiers (base mod 27, extended mod 81)."""
import sys, time, signal
from fractions import Fraction as Fr
from collections import Counter
import geo3
from geo3 import roots_cells
from joint import gsplit
from tree3 import status, dsplit, root_state, CENTRES
from masks2 import two_adic
from masks3 import mask_leaf
BASE=[(e,f) for f in (0,1) for e in range(5)]
from tree3 import DEPTH2
TIER={0:(BASE,27),1:(list(CENTRES)+DEPTH2,81)}
AVC={}
def av(G,tier):
    key=(G['T'],G['f'],G['g'],G['cs'],G['I'],tier)
    if key not in AVC:
        geo3.ALLOWED[0]=TIER[tier][0]; AVC[key]=geo3.avail3(G)
    return AVC[key]
def is3dep(c): return c[1]>=1 or c[5][0] in ('B111','F236')
STAT={'nodes':0,'leaf':0,'mask':0,'fail':0,'masktests':0,'tier1':0}
FAILS=[]; MC={}
def evaluate(G,S,tier):
    """'empty' | ('ok',c) | ('mask',) | ('open',needs)"""
    A=av(G,tier)
    if A is None: return ('empty',)
    needs=Counter()
    for c in A:
        st=two_adic(c,S,G['g'])
        if st[0]=='ok' and not is3dep(c): return ('ok',c)
        if st[0]=='need':
            v=st[1]
            if isinstance(v,tuple) and v[1]==2: v=('Z',0 if S['Z'][0][1]<=S['Z'][1][1] else 1)
            needs[v]+=1
    key=(G['T'],G['f'],G['g'],G['cs'],G['I'],S['Z'],S['ell'],tier)
    if key not in MC:
        STAT['masktests']+=1
        MC[key]=mask_leaf(A,S,G['g'],G['cs'],TIER[tier][1])
    if MC[key] is None: return ('mask',)
    return ('open',needs)
def closed(r): return r[0] in ('empty','ok','mask')
def choose(G,S,tier,needs):
    opts=[]
    for v,cnt in needs.most_common(4):
        if v=='ell' and S['ell'][1]>=10: continue
        if isinstance(v,tuple) and S['Z'][v[1]][1]>=8: continue
        kids=dsplit(S,v)
        opts.append((sum(closed(evaluate(G,K,tier)) for K in kids)/len(kids),cnt,('d',v)))
    gk=gsplit(G)
    if gk is not None:
        opts.append((sum(closed(evaluate(K,S,tier)) for K in gk)/len(gk),-1,('g',None)))
    if not opts: return None
    return max(opts,key=lambda o:(o[0],o[1]))[2]
def solve(G,S,tier=0,depth=0):
    STAT['nodes']+=1
    r=evaluate(G,S,tier)
    if r[0]=='empty': return ('empty',)
    if r[0]=='ok': STAT['leaf']+=1; return ('leaf',r[1])
    if r[0]=='mask': STAT['mask']+=1; return ('mask',tier)
    ch=choose(G,S,tier,r[1]) if depth<90 else None
    if ch is None:
        if tier==0:
            STAT['tier1']+=1
            return ('tier',1,solve(G,S,1,depth))
        STAT['fail']+=1; FAILS.append((G,S)); return ('fail',G,S)
    if ch[0]=='d': return ('d',ch[1],[solve(G,K,tier,depth+1) for K in dsplit(S,ch[1])])
    return ('g',[solve(K,S,tier,depth+1) for K in gsplit(G)])
def size(t):
    if t[0]=='d': return 1+sum(size(c) for c in t[2])
    if t[0]=='g': return 1+sum(size(c) for c in t[1])
    if t[0]=='tier': return 1+size(t[2])
    return 1
if __name__=='__main__':
    import joint
    joint.MIN=Fr(1,2**int(sys.argv[3])) if len(sys.argv)>3 else joint.MIN
    cells=list(roots_cells(Fr(935),Fr(1873,2)))
    def h(s,f): raise KeyboardInterrupt
    signal.signal(signal.SIGALRM,h)
    for idx in map(int,sys.argv[1].split(',')):
        b=dict(STAT); t0=time.process_time(); signal.alarm(int(sys.argv[2]))
        try:
            t=solve(cells[idx],root_state()); signal.alarm(0); res='done'
        except KeyboardInterrupt: res='TIMEOUT'
        print(idx,res,{k:STAT[k]-b[k] for k in STAT},'cpu',round(time.process_time()-t0,1),flush=True)
        FAILS.clear()
