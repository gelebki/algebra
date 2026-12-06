"""Pointwise coverage of the SixScale target at D = c 2^a: r = D s, s uniform in [187.5 D^2, 375 D^2].
Six-term rules (exact Legendre predicates, pilot.ALL plus 445 mod 12) at H = kappa D (kappa in 2^u 3^v, H integer),
m = (3r + S1 H - S3 H^3)/(3H) integral, cap test."""
import random, sys
from fractions import Fraction as F
from pilot import ALL, nonexc
ALL=dict(ALL); ALL['R445_12']=((4,4,5),lambda m,H:m<=64*H*H,lambda m:m%12==1 and m>1)
KAP=[F(2**u*3**v) for u in range(-4,5) for v in range(0,3)]
def covered(r,D,names=None):
    for kap in KAP:
        H=kap*D
        if H.denominator!=1: continue
        H=int(H)
        for nm,(c,cap,P) in ALL.items():
            if names and nm not in names: continue
            S3=sum(x**3 for x in c); S1=sum(c)
            num=3*r+S1*H-S3*H**3
            if num<0 or num%(3*H): continue
            m=num//(3*H)
            if cap(m,H) and P(m): return (nm,str(kap))
    return None
if __name__=='__main__':
    a=21; N=int(sys.argv[1]); rng=random.Random(5)
    for c0 in (64,72,81,96,108):
        D=c0*2**a; hit=0; miss=[]
        for _ in range(N):
            s=rng.randrange(375*D*D//2+1, 375*D*D+1); r=D*s
            w=covered(r,D)
            if w: hit+=1
            else: miss.append(s)
        xs=sorted(round(s/D**2,1) for s in miss)
        print(c0, f'covered {hit}/{N}', 'miss s/D^2 sample', xs[:8], '...', xs[-4:] if xs else '')
