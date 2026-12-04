import random, sys, time
from menu import *
a=4; H=2**a
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 7)
for ex in [9,12,15]:
    N=int(sys.argv[1]); fails=[]; t0=time.time()
    for _ in range(N):
        n=random.randrange(10**ex,10**(ex+1))
        J=2*icbrt(n//H**3)+2
        if not candidates_fast(n,H,J): fails.append(n)
    print(f"n~1e{ex}: all 3-smooth h = 16*j, j<= {J}: {len(fails)}/{N} fail   ({time.time()-t0:.0f}s)  e.g. {fails[:3]}")
    sys.stdout.flush()
