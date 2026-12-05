from intervals import *
import intervals, random, sys
from fractions import Fraction as Fr
a=int(sys.argv[3]); H=2**a; random.seed(int(sys.argv[1])); N=int(sys.argv[2])
P2=[Fr(1,8),Fr(1,4),Fr(1,2),Fr(1),Fr(2),Fr(4),Fr(8),Fr(16)]
intervals.centres=lambda H,dmax: P2
hits={'[919,1013]':0,'[1878,2209]':0}; ex=[]
for _ in range(N):
    n=random.randrange(512*H**3,4096*H**3); n-=n%4
    dI,pI,log,L=cover_class(n,H,3); g=gaps(dI,n,L,H)
    for x,y,_ in g:
        if y>=919 and x<=1013: hits['[919,1013]']+=1; ex.append((n,round(x,2),round(y,2)))
        if y>=1878 and x<=2209: hits['[1878,2209]']+=1; ex.append((n,round(x,2),round(y,2)))
print(f"a={a} N={N}: gaps meeting the two ranges: {hits}; examples {ex[:6]}")
