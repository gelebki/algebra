"""Geometric shot multiplicity (residues ignored): for cells of [K,8K) x [0,1), the number of valid (i,j,row) shots.
Usage: python3 geomap.py K maxI nuparts tparts"""
import sys
from fractions import Fraction as Fr
from rows import rows
K=Fr(sys.argv[1]); maxI=int(sys.argv[2]); P=int(sys.argv[3]); T=int(sys.argv[4]); delta=Fr(1,1000)
ROWS=rows(3)
def nshots(nu1,nu2,t1,t2):
    c=0; L=[]
    for i in range(maxI+1):
        q=int(t1*2**i)
        if int(t2*2**i - Fr(1,10**9))!=q: return None
        tau1=t1*2**i-q; tau2=t2*2**i-q
        for j in range(64):
            if Fr(4,3)*(tau1+j)**3>8**i*nu2: break
            for r in ROWS:
                gmin=8**i*nu1-Fr(4,3)*(tau2+j)**3-Fr(r['A'],3); gmax=8**i*nu2-Fr(4,3)*(tau1+j)**3-Fr(r['A'],3)
                if gmin>=0 and gmax<=r['m']**3-delta: c+=1; L.append((i,j,r['t']))
    return c,L
zero=0; hist={}
for p in range(P):
    nu1=K+7*K*p/P; nu2=K+7*K*(p+1)/P
    line=""
    for s in range(T):
        c,L=nshots(nu1,nu2,Fr(s,T),Fr(s+1,T))
        hist[c]=hist.get(c,0)+1
        if c==0: zero+=1
        line+=str(min(c,9))
    print(f"nu {float(nu1):7.3f}: {line}")
print("histogram of shot counts per cell:",sorted(hist.items()),"zero cells:",zero)
