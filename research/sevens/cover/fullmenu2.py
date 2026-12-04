import random, sys, time
from menu import *
a=4; H=2**a; random.seed(11)
for ex,N in [(12,3000),(15,3000),(18,2000),(21,1000)]:
    fails=[]; t0=time.time()
    for _ in range(N):
        n=random.randrange(10**ex,10**(ex+1)); J=2*icbrt(n//H**3)+2
        if not candidates_fast(n,H,J): fails.append(n)
    print(f"n~1e{ex}: {len(fails)}/{N} fail ({time.time()-t0:.0f}s) {fails[:2]}"); sys.stdout.flush()
