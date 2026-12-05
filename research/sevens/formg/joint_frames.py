"""Joint forcing: for a target (B, lam, c), keep EVERY frame E (|E_ij|<=R, |det|<=DMAX), not one representative,
and call a class rho of m' = lam*m (mod K) forced if every B-vector V mod K with B(V)=rho has a B-symmetric image in
at least one sublattice E Z^3 (different vectors may use different frames).  Applied to the NOTFORCED candidates
of the full-menu misses."""
import itertools, sys
import numpy as np
from math import gcd
from functools import reduce
from frames import aut, det3, adj3
def all_frames(B,target,R=3,DMAX=64):
    cols=[c for c in itertools.product(range(-R,R+1),repeat=3) if any(c) and next(x for x in c if x)>0]
    nrm=lambda c: B[0]*c[0]**2+B[1]*c[1]**2+B[2]*c[2]**2
    ip=lambda a,b: B[0]*a[0]*b[0]+B[1]*a[1]*b[1]+B[2]*a[2]*b[2]
    out={}
    for a,b,c in itertools.combinations(cols,3):
        if ip(a,b) or ip(a,c) or ip(b,c): continue
        n=(nrm(a),nrm(b),nrm(c)); lam=reduce(gcd,n)
        if tuple(sorted(x//lam for x in n))!=tuple(sorted(target)): continue
        E=[[a[i],b[i],c[i]] for i in range(3)]; d=abs(det3(E))
        if d==0 or d>DMAX: continue
        out.setdefault(lam,[]).append(E)
    return out
def forced_union(B,Es,K):
    r=np.arange(K); V=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3)
    ok=np.zeros(len(V),bool)
    for E in Es:
        d=abs(det3(E)); A=adj3(E)
        for p,sg in aut(B):
            W=V[:,list(p)]*np.array(sg); ok|=np.all((W@A.T)%d==0,axis=1)
    val=(B[0]*V[:,0]**2+B[1]*V[:,1]**2+B[2]*V[:,2]**2)%K
    allv=np.bincount(val,minlength=K); good=np.bincount(val[ok],minlength=K)
    return {rho for rho in range(K) if allv[rho]>0 and good[rho]==allv[rho]}, len(Es)
if __name__=='__main__':
    cases=[((4,5,9),),((4,4,5),),((2,8,9),),((5,8,8),),((4,5,5),)]
    for (c,) in cases:
        for B in ((1,1,5),(1,1,1)):
            F=all_frames(B,c)
            for lam,Es in F.items():
                dets=sorted({abs(det3(E)) for E in Es})
                K=8
                for d in dets: K=K*d//gcd(K,d)
                while K<64: K*=2
                if K>96: K=96 if 96%K==0 else K
                fs,ne=forced_union(B,Es,K)
                single=set()
                print(f'target {c} from {B} lam {lam}: frames {ne} dets {dets} K {K}: jointly forced classes of lam*m: {len(fs)}/{K}',flush=True)
