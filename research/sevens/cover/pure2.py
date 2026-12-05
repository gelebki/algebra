from intervals import *
import intervals, random, sys, bisect
from fractions import Fraction as Fr
a=30; H=2**a; random.seed(int(sys.argv[1])); N=int(sys.argv[2])
P2=[Fr(1,8),Fr(1,4),Fr(1,2),Fr(1),Fr(2),Fr(4),Fr(8),Fr(16)]
intervals.centres=lambda H,dmax: P2
bins=[0]*64; edges=[512*8**(i/64) for i in range(65)]; ncl=0
for _ in range(N):
    n=random.randrange(512*H**3,4096*H**3); n-=n%4
    dI,pI,log,L=cover_class(n,H,3); g=gaps(dI,n,L,H)
    if g: ncl+=1
    for x,y,_ in g:
        i=bisect.bisect_right(edges,x)-1; j=bisect.bisect_right(edges,y)-1
        for k in range(max(i,0),min(j,63)+1): bins[k]+=1
print(f"pure 2-power centres 1/8..16: {ncl}/{N} classes have a gap; per-bin counts:")
print(" ".join(f"{edges[i]:.0f}:{b}" for i,b in enumerate(bins)))
