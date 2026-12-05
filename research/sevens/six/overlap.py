"""Unbiased per-k study: for each target n, ALL admissible k (k = k0 mod 8, r = n - tet k in band, 4|r);
tests on the SAME residuals: Watson divisor, six-term centred, six-term with lifts."""
import random, sys, time
from sympy import divisors
from sixcore import Q, check_witness
from sixfast import six_hits
sys.path.insert(0,'../cover')
from watson_band import icbrt
def watson(r):
    lo=icbrt(4*r)+1; hi=icbrt(8*r); m=r
    while m%2==0: m//=2
    return any(lo<=M<=hi and M**3<8*r and 4*r<M**3 for M in divisors(m))
a=int(sys.argv[1]); N=int(sys.argv[2]); rng=random.Random(int(sys.argv[3])); H=2**a; h=8*H; X=H**3
LIFTS=(-3,-2,-1,0,1,2,3)
tot=dict(k=0,W=0,C=0,L=0,WorL=0,both=0); worst=[]; t0=time.time(); bad_targets=0
for _ in range(N):
    n=rng.randrange(1873*X,8*1873*X); k0=2*(n%4)
    lo=n-1873*X//2; hi=n-935*X
    k=icbrt(6*lo); k-= (k-k0)%8
    ks=[]
    while Q(k)<=hi:
        if Q(k)>=lo and Q(k)>=0: ks.append(k)
        k+=8
    res=[]
    for k in ks:
        r=n-Q(k); assert r%4==0 and 935*X<=r and 2*r<=1873*X
        W=watson(r); C=bool(six_hits(r,h,limit=1)); L=C or bool(six_hits(r,h,lifts=LIFTS,limit=1))
        if L:
            hh=six_hits(r,h,lifts=LIFTS,limit=1)[0]; ok,_=check_witness(r,h,hh[0],hh[1],hh[2],hh[3]); assert ok
        res.append((W,C,L))
    for W,C,L in res:
        tot['k']+=1; tot['W']+=W; tot['C']+=C; tot['L']+=L; tot['WorL']+=(W or L); tot['both']+=(W and L)
    nfail=sum(1 for W,C,L in res if not (W or L))
    if res and nfail==len(res): bad_targets+=1
    worst.append((nfail,len(res)))
k=tot['k']
print(f'a={a}: targets {N}, residuals {k} (admissible k per target: min {min(x[1] for x in worst)}, max {max(x[1] for x in worst)})')
print(f'  per-residual rates: Watson {tot["W"]/k:.3f}  six-centred {tot["C"]/k:.3f}  six-lifted {tot["L"]/k:.3f}  Watson-or-six {tot["WorL"]/k:.3f}  both {tot["both"]/k:.3f}  (product if independent {tot["W"]/k*tot["L"]/k:.3f})')
print(f'  targets with every admissible k failing both: {bad_targets}/{N};  time {time.time()-t0:.0f}s')
