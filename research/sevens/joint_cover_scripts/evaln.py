# Exact evaluator for an actual integer n: all certified options (scale b, form, root, lift).
# An option = (b, F, w) with w = rho_j + t r >= 0, K = (n - C_F(r) - Q(w))/r integer, 0 <= K <= cap(F,r),
# K mod 2^7 in cert2(F), K mod 3^6 in cert3(F).  Then n = Q(w) + C_F(r) + r F(vars) gives 7 tetrahedral numbers.
import json, math
from fractions import Fraction as Fr
from common import *
def icbrt(x):
    if x<=0: return 0
    y=int(round(x**(1/3)))
    while y**3>x: y-=1
    while (y+1)**3<=x: y+=1
    return y
def load(path='forms.json'):
    F=json.load(open(path))
    for x in F:
        x['ft']=tuple(map(tuple,x['f'])); x['c2s']=set(x['c2']); x['c3s']=set(x['c3'])
        x['gF']=Fr(*x['g'])
    return F
def options(n,F,bmin=1,certified_only=True,maxper=None):
    out=[]
    M=1
    while 27**M<=8*n: M+=1
    om=roots3(n,M+3)
    for b in range(bmin,M+1):
        r=3**b
        if r**3>48*n: break
        rho=[w%r for w in om]
        for x in F:
            C=const(x['ft'],r); N=n-C
            if N<0: continue
            cp=cap(x['ft'],r)
            # need 0 <= (N-Q(w))/r <= cp  <=>  N - cp r <= Q(w) <= N
            wlo=max(0,icbrt(6*max(N-cp*r,0))-2); whi=icbrt(6*N)+2
            for j in range(3):
                w=rho[j]
                if w<wlo: w+=((wlo-w)//r)*r
                while w<=whi:
                    D=N-Q(w)
                    if D%r==0:
                        K=D//r
                        if 0<=K<=cp:
                            ok=(K%128 in x['c2s']) and (K%729 in x['c3s'])
                            if ok or not certified_only: out.append((b,x['ft'],j,w,K,ok))
                    w+=r
    return out
def build7(n,opt):
    """rebuild 7 tetrahedral-number arguments from an option, using explicit search for the ternary rep."""
    b,f,j,w,K,ok=opt; r=3**b
    rep=find_rep(f,K,r)
    if rep is None: return None
    args=[w]
    for (t,k),v in zip(f,rep):
        if t=='T':
            s=k*r; R=(s-1)//2       # pair sum s: Q(R+1+x)+Q(R-x)
            args+= [R+1+v, R-v]
        else:
            R=k*r; args+=[R+v,R-v]
    return args
def isqrt(n): return math.isqrt(n)
def find_rep(f,K,r):
    """find variables with sum_T k T(x) + sum_S j e^2 = K respecting bounds, by search on two vars + sqrt test on last."""
    f=list(f)
    # order: put a coefficient with cheapest last-variable solve last
    last=f[-1]; a,bv=f[0],f[1]
    def vals(p,K):
        t,k=p
        v=0
        while True:
            val=k*(v*(v+1)//2 if t=='T' else v*v)
            if val>K: return
            yield v,val
            v+=1
    for v0,x0 in vals(a,K):
        for v1,x1 in vals(bv,K-x0):
            rem=K-x0-x1
            t,k=last
            if rem%k: continue
            m=rem//k
            if t=='T':
                d=8*m+1; s=isqrt(d)
                if s*s==d: return (v0,v1,(s-1)//2)
            else:
                s=isqrt(m)
                if s*s==m: return (v0,v1,s)
    return None
