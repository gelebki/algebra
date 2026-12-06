# For odd m <= N: minimal |x| over reps m = x^2 + 2y^2 + 3z^2. Tabulate T = {2y^2+3z^2}.
import numpy as np, math
N=10**7
T=np.zeros(N+1,bool)
for y in range(int(math.isqrt(N//2))+1):
    b=2*y*y; zs=np.arange(int(math.isqrt((N-b)//3))+1); T[b+3*zs*zs]=True
INF=10**9
best=np.full(N+1,INF,np.int64)
for x in range(int(math.isqrt(N)),-1,-1):
    x2=x*x
    idx=np.nonzero(T[:N+1-x2])[0]+x2
    best[idx]=x
m=np.arange(N+1)
odd=(m%2==1)
f4=np.nonzero(odd & (4*best.astype(np.float64)**2>m))[0]
f3=np.nonzero(odd & (3*best.astype(np.float64)**2>2*m))[0]
print('odd m<=1e7 failing 4x^2<=m:',len(f4),'largest',f4.max(), list(f4))
print('failing 3x^2<=2m:',list(f3))
print('unrepresented odd:',int((odd&(best==INF)).sum()))
