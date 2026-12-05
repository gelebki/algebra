"""Step 3: integral frames E (|E_ij|<=3, |det E|<=16) with three mutually B-orthogonal columns for
B = G = diag(1,1,5) or I.  E^T B E = diag(n1,n2,n3) = lam * diag(c) (c primitive).
Rule: M represented by diag(c) whenever m' = lam*M is B-represented and EVERY B-vector V of norm m'
can be moved by a symmetry of B into E Z^3.  Decided exactly modulo K (K multiple of 8 and |det E|):
membership of V depends on V mod |det E| (adj(E) V = 0 mod det), and B(V) mod K on V mod K.
A residue rho of m' mod K is FORCED if every V mod K with B(V)=rho (mod K) has a symmetric image in
E Z^3 mod |det|; VACUOUS if no V has B(V)=rho (then m' is not B-represented).  Output: rules.json."""
import itertools, json, sys
import numpy as np
from math import gcd
from functools import reduce
def aut(B):
    out=set()
    perms=[(0,1,2),(1,0,2)] if B==(1,1,5) else list(itertools.permutations(range(3)))
    for p in perms:
        for sg in itertools.product((1,-1),repeat=3): out.add((p,sg))
    return sorted(out)
def det3(E):
    return int(round(np.linalg.det(np.array(E,dtype=float))))
def adj3(E):
    E=np.array(E,dtype=np.int64); A=np.zeros((3,3),np.int64)
    for i in range(3):
        for j in range(3):
            m=np.delete(np.delete(E,i,0),j,1); A[j,i]=(-1)**(i+j)*(m[0,0]*m[1,1]-m[0,1]*m[1,0])
    return A
def frames(B,R=3,DMAX=16):
    cols=[c for c in itertools.product(range(-R,R+1),repeat=3) if any(c)]
    cols=[c for c in cols if next(x for x in c if x)>0]                # sign-normalised
    nrm=lambda c: B[0]*c[0]**2+B[1]*c[1]**2+B[2]*c[2]**2
    ip=lambda a,b: B[0]*a[0]*b[0]+B[1]*a[1]*b[1]+B[2]*a[2]*b[2]
    seen={}
    for a,b,c in itertools.combinations(cols,3):
        if ip(a,b) or ip(a,c) or ip(b,c): continue
        E=[[a[i],b[i],c[i]] for i in range(3)]; d=det3(E)
        if d==0 or abs(d)>DMAX: continue
        n=(nrm(a),nrm(b),nrm(c)); lam=reduce(gcd,n); cc=tuple(x//lam for x in n)
        key=(tuple(sorted(zip(cc,(a,b,c)))),)
        seen.setdefault((tuple(sorted(cc)),lam,abs(d)),E)
    return seen
def forced(B,E,K):
    d=abs(det3(E)); A=adj3(E); G=aut(B)
    r=np.arange(K); V=np.stack(np.meshgrid(r,r,r,indexing='ij'),-1).reshape(-1,3)
    ok=np.zeros(len(V),bool)
    for p,sg in G:
        W=V[:,list(p)]*np.array(sg)
        ok|=np.all((W@A.T)%d==0,axis=1)
    val=(B[0]*V[:,0]**2+B[1]*V[:,1]**2+B[2]*V[:,2]**2)%K
    allv=np.bincount(val,minlength=K); good=np.bincount(val[ok],minlength=K)
    return [int(rho) for rho in range(K) if allv[rho]>0 and good[rho]==allv[rho]]
if __name__=='__main__':
    out=[]
    for B in ((1,1,5),(1,1,1)):
        F=frames(B); print(B,'distinct (c,lam,|det|) frames:',len(F),flush=True)
        for (c,lam,d),E in sorted(F.items(),key=lambda t:(t[0][2],t[0][0])):
            if d==1: continue                                   # unimodular: B itself
            K=8*d//gcd(8,d)
            while K*2<=64: K*=2                                 # refine to at least 64
            fr=forced(B,E,K)
            if fr: out.append(dict(B=B,c=c,lam=lam,det=d,K=K,forced=fr,E=E))
    json.dump(out,open('rules.json','w'))
    for o in out: print(o['B'],o['c'],'lam',o['lam'],'|det|',o['det'],'K',o['K'],'#forced',len(o['forced']),o['forced'][:12])
    print('rules with a forced class:',len(out))
