from intervals import *
import random, sys
a=30; H=2**a; random.seed(int(sys.argv[1])); N=int(sys.argv[2])
bins=[0]*64; edges=[512*8**(i/64) for i in range(65)]
import bisect
for _ in range(N):
    n=random.randrange(512*H**3,4096*H**3); n-=n%4
    dI,pI,log,L=cover_class(n,H,0); g=gaps(dI,n,L,H)
    for x,y,_ in g:
        i=bisect.bisect_right(edges,x)-1; j=bisect.bisect_right(edges,y)-1
        for k in range(max(i,0),min(j,63)+1): bins[k]+=1
print(" ".join(f"{edges[i]:.0f}:{b}" for i,b in enumerate(bins)))
