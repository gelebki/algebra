import random, sys, time
from menu import *
a=12; H=2**a; random.seed(int(sys.argv[3]))
g=int(sys.argv[1]); N=int(sys.argv[2]); jl=smooth3(2**(g+1))
f=[];hist={}; t0=time.time()
for _ in range(N):
    t=8**g*(8**random.random()); n=int(t*H**3); n+=(-n)%4
    d=candidates_all(n,H,None,detail=True,jlist=jl); s=sum(1 for c in d if c[3])
    hist[min(s,5)]=hist.get(min(s,5),0)+1
    if s==0: f.append(n)
print(f"n=0 mod 4, g={g}, j<= {2**(g+1)}: fails {len(f)}/{N}; histogram of #successes (5 = >=5): {dict(sorted(hist.items()))}; {time.time()-t0:.0f}s; fails {f[:3]}")
