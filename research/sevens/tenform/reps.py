import numpy as np, math, sys
from math import isqrt
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 2*10**6
CL={'L0':[[5,0,0],[0,16,0],[0,0,16]],'L1':[[4,0,-2],[0,16,0],[-2,0,21]],
    'L2':[[13,5,-5],[5,13,3],[-5,3,13]],'L3':[[4,-2,0],[-2,5,0],[0,0,80]]}
def counts(G,N):
    # brute force r(n) for n<=N, positive definite ternary, using bounds from the inverse Gram
    import itertools
    Gm=np.array(G,dtype=np.int64); Ginv=np.linalg.inv(Gm.astype(float))
    B=[int(math.isqrt(int(N*Ginv[i][i]))+1) for i in range(3)]
    r=np.zeros(N+1,dtype=np.int64)
    x=np.arange(-B[0],B[0]+1)
    for z in range(-B[2],B[2]+1):
        for y in range(-B[1],B[1]+1):
            q=G[0][0]*x*x+2*(G[0][1]*y+G[0][2]*z)*x+G[1][1]*y*y+2*G[1][2]*y*z+G[2][2]*z*z
            q=q[q<=N]; np.add.at(r,q,1)
    return r
R={k:counts(G,NMAX) for k,G in CL.items()}
np.savez_compressed(f'reps_{NMAX}.npz',**R)
idx=np.arange(5,NMAX+1,8)
for k in CL:
    miss=idx[R[k][idx]==0]; print(k,"misses on N=5 mod 8:",len(miss),"largest",miss[-12:].tolist() if len(miss) else None)
spn0=idx[(R['L0'][idx]==0)&(R['L3'][idx]==0)]; spn1=idx[(R['L1'][idx]==0)&(R['L2'][idx]==0)]
print("not rep by spn(L0)={L0,L3}:",spn0[:40].tolist(), len(spn0))
print("not rep by spn'={L1,L2}:",spn1[:40].tolist(), len(spn1))
# genus-average check (Siegel): weighted by 1/|O|
w={'L0':1/16,'L1':1/8,'L2':1/16,'L3':1/8}
