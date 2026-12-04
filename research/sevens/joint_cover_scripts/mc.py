import random, sys, time
from evaln import *
F=load()
random.seed(int(sys.argv[2])); lo,hi=float(sys.argv[1].split(':')[0]),float(sys.argv[1].split(':')[1])
N=int(sys.argv[3])
hist={}
t0=time.time()
for i in range(N):
    n=random.randrange(int(10**lo),int(10**hi))
    o=options(n,F)
    c=len(o); hist[min(c,20)]=hist.get(min(c,20),0)+1
    if c<=1: print("LOW",n,c,o,flush=True)
print("range 1e%s-1e%s samples %d hist(#certified options, capped 20):"%(lo,hi,N),sorted(hist.items()),"time %.0fs"%(time.time()-t0))
