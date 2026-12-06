"""Simulate finer valuation: residues mod 4096 (t mod 4096, S mod 4096), mu known mod 2^(12-dd);
non-exceptional test from N mod 256."""
import numpy as np, sys, collections
from export import box_witnesses, S1
MOD=4096; INV3=2731
def safe256(N):
    N%=256
    if N==0: return False
    v=(N & -N).bit_length()-1
    if v%2==1: return True
    o=N>>v; bits=8-v
    if bits>=3: return o%8!=7
    return o%4==1
SAFE=np.array([safe256(N) for N in range(256)])
def cls(rid,mu):   # mu: array mod 256
    m4=mu%4
    if rid==0: return SAFE[mu]
    if rid==1: return SAFE[(5*mu)%256]
    if rid==2: return ((m4==0)|(m4==1))&SAFE[mu]
    if rid==3: return (m4==0)&SAFE[mu]
    if rid in (4,5): return mu%8==7
    if rid==6: return (m4==0)&SAFE[(5*mu)%256]
    if rid==7: return SAFE[(2*mu)%256]
    if rid==8: return SAFE[mu]
bv=np.arange(MOD)
def cov(ws,a):
    c_=np.zeros(MOD,bool)
    for rid,dd,j in ws:
        c=(bv+INV3*S1[rid]*2**dd-INV3*j*(12*a*a-1))%MOD
        ok=(c%2**dd==0)
        c_|=ok&cls(rid,(c>>dd)%256)
    return c_
def interval():
    tot=den=0
    for q in (310,311):
        for tau in range(16):
            ws=box_witnesses(q,tau)
            # classes of a (t mod 4096, a=1 mod 4) by a^2 mod 1024 (with a mod 4 fixed): group
            grp=collections.Counter(((a*a)%1024) for a in range(1,MOD,4))
            rep={}
            for a in range(1,MOD,4): rep.setdefault((a*a)%1024,a)
            for r,mult in grp.items():
                tot+=mult*int(cov(ws,rep[r]).sum())
            den+=1024*MOD
    print('interval coverage mod 4096:',tot/den,'uncovered',den-tot,'of',den)
def band(step):
    tot=den=0
    grp=collections.Counter(((a*a)%1024) for a in range(MOD)); rep={}
    for a in range(MOD): rep.setdefault((a*a)%1024,a)
    cache={}
    for q in range(0,1400,step):
        for tau in range(16):
            ws=tuple(box_witnesses(q,tau))
            if ws not in cache: cache[ws]=sum(m*int(cov(ws,rep[r]).sum()) for r,m in grp.items())
            tot+=cache[ws]; den+=MOD*MOD
    print('band sample (every',step,'strips) coverage mod 4096:',tot/den)
if __name__=='__main__':
    interval()
    if len(sys.argv)>1: band(int(sys.argv[1]))
