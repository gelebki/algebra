"""REPORT25 §4: one explicit complete miss for EVERY k in [K1, K2] (deterministic: nu = 27/20, seed = k),
each re-verified from scratch by selector.select.  Writes allk_misses.txt (k, n)."""
import sys, random
from fractions import Fraction as Fr
from selector import *
from construct import search
K1,K2=int(sys.argv[1]),int(sys.argv[2]); nu=Fr(27,20)
ENDPOINT=4962545917459763548345479408217967022324565755
out=open(f'allk_misses_{K1}_{K2}.txt','w'); fails=[]
for k in range(K1,K2+1):
    random.seed(k); found=None
    for attempt in range(50):
        R2=2*random.randrange(1<<(k+1))
        n,amax=search(k,nu,R2)
        if n is not None:
            kk,lv,first=select(n)
            if kk==k and first is None: found=(n,amax,attempt); break
    if found is None: fails.append(k); print(f"k={k}: NOT FOUND",flush=True); continue
    n,amax,att=found
    out.write(f"{k} {n}\n"); out.flush()
    if k%25==0 or k==K1: print(f"k={k}: complete miss over a=0..{amax} (attempt {att}); n > endpoint: {n>ENDPOINT}",flush=True)
print(f"k in [{K1},{K2}]: complete misses found for {K2-K1+1-len(fails)} values; failures {fails}")
