# Unrestricted staggered search for one n: all r>=1, d in {+1,-1}, all w>=0, 0<=z<=r+d, any K>=0 with K = x^2+y^2, x,y<=r.
import sys
from math import isqrt
def Q(w): return (w**3-w)//6
def rep2(K,r):
    for x in range(0,min(r,isqrt(K))+1):
        y2=K-x*x; y=isqrt(y2)
        if y*y==y2 and y<=r: return (x,y)
    return None
def full(n,stop_first=False):
    sols=[]
    r=1
    while r*r*(r-1)<=n:
        for d in (1,-1):
            c=r+d
            if c<0: continue
            base=r*r*(r+d) if d==1 else r*r*(r-1)
            if base>n: continue
            w=0
            while Q(w)<=n-base:
                M=n-base-Q(w)
                for z in range(0,c+1):
                    R=M-c*z*z
                    if R<0: break
                    if R%r: continue
                    K=R//r
                    if K>2*r*r: continue
                    xy=rep2(K,r)
                    if xy: sols.append((r,d,w,z,K,xy))
                    if sols and stop_first: return sols
                w+=1
        r+=1
    return sols
n=int(sys.argv[1]); s=full(n)
print(n,"#solutions:",len(s)); print(s[:5])
for (r,d,w,z,K,(x,y)) in s[:3]:
    base=r*r*(r+d); assert n==Q(w)+base+r*(x*x+y*y)+(r+d)*z*z
