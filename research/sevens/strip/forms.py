import numpy as np, sys
def rep(c,N):
    a,b,cc=c; R=np.zeros(N+1,bool)
    import math
    for x in range(int(math.isqrt(N//a))+1):
        for y in range(int(math.isqrt((N-a*x*x)//b))+1):
            base=a*x*x+b*y*y
            zs=np.arange(int(math.isqrt((N-base)//cc))+1)
            R[base+cc*zs*zs]=True
    return R
N=200000
for c in [(4,5,6),(1,5,6),(4,5,9),(4,4,5),(4,5,5),(2,2,5),(1,2,2),(1,1,20),(2,3,6),(1,2,3)]:
    R=rep(c,N); miss=np.nonzero(~R)[0]
    big=miss[miss>N//4]
    # classify missing by residue mod 64 and mod 5,3
    print(c,'#miss',len(miss),'first',list(miss[:25]),'... large misses count',len(big), 'res mod 32 of large:',sorted(set((big%32).tolist()))[:20], 'mod 3:',sorted(set((big%3).tolist())),'mod5:',sorted(set((big%5).tolist())))
