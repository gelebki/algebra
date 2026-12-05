"""Independent (numpy) reimplementation of the direct fixed-form band check, C=5, h=5D, u=Dv/4:
   4N_v = (20+v)X^2 + 20y^2 + (20-v)Z^2,  N_v = s - 5(h^2-1+2u^2),  X<=h+u, y<=h, Z<=h-u.
Reports misses, the number of eligible v per s (min, histogram), and for each miss and each v
the reason: negative N_v / local obstruction / no integral solution / all solutions outside the box.
Usage: python3 ffanalyze.py D [D ...]"""
import sys, numpy as np
from math import isqrt
from itertools import product
def form(v): return (20+v,20,20-v)
def box_reps(D,v,Amax):
    h=5*D; u=D*v//4; a,b,c=form(v)
    R=np.zeros(Amax+1,bool)
    X=np.arange(0,h+u+1); Z=np.arange(0,h-u+1); Y=np.arange(0,h+1)
    q=(a*X[:,None]**2+c*Z[None,:]**2).ravel(); q=np.unique(q[q<=Amax])
    for y in Y:
        t=q+b*y*y; R[t[t<=Amax]]=True
    return R
def local_ok(A,coef,p):
    """A represented by sum coef_i x_i^2 over Z_p: exact check of solvability mod p^k,
    k = v_p(A) + v_p(prod coef) + (4 if p == 2 else 2) (beyond Hensel precision)."""
    def val(n):
        k=0
        while n and n%p==0: n//=p; k+=1
        return k
    pr=1
    for x in coef:
        if x: pr*=x
    k=val(A)+val(pr)+(4 if p==2 else 2); m=p**k
    x=np.arange(m,dtype=np.int64); S=np.unique(x*x%m)
    V=[np.unique(c*S%m) for c in coef]
    ind=np.zeros(m,bool); ind[V[0]]=True
    T=np.zeros(m,bool)
    for r in V[1]: T|=np.roll(ind,int(r))
    return bool(T[(A-V[2])%m].any())
def any_rep(A,coef):
    a,b,c=coef
    for X in range(isqrt(A//a)+1):
        r1=A-a*X*X
        for y in range(isqrt(r1//b)+1):
            r2=r1-b*y*y
            if c==0:
                if r2==0: return (X,y,0)
                continue
            if r2%c==0:
                z2=r2//c; z=isqrt(z2)
                if z*z==z2: return (X,y,z)
    return None
def primes_of(n):
    ps=set(); d=2
    while d*d<=n:
        while n%d==0: ps.add(d); n//=d
        d+=1
    if n>1: ps.add(n)
    return ps
for D in map(int,sys.argv[1:]):
    h=5*D; lo=375*D*D//2; hi=375*D*D
    cover=np.zeros(hi-lo+1,np.int32)
    Amax=4*(hi-5*(h*h-1))
    per_v={}
    for v in range(21):
        u=D*v//4; base=5*(h*h-1+2*u*u)
        R=box_reps(D,v,Amax)
        s=np.arange(lo,hi+1); A=4*(s-base); ok=(A>=0)&(A<=Amax)
        hit=np.zeros_like(ok); hit[ok]=R[A[ok]]
        cover+=hit; per_v[v]=int(hit.sum())
    miss=[lo+i for i in np.nonzero(cover==0)[0]]
    hist=np.bincount(cover)
    print(f'D={D}: residuals {hi-lo+1}, misses {len(miss)} {miss[:10]}; min #v {cover.min()}; #s with exactly 1 v: {int((cover==1).sum())}; per-v coverage {per_v}')
    thin=[lo+i for i in np.nonzero(cover==1)[0]][:5]
    print('   thin examples (one v):',thin)
    for s in miss[:6]:
        reasons={}
        for v in range(21):
            u=D*v//4; N=s-5*(h*h-1+2*u*u); A=4*N; coef=form(v)
            if N<0: reasons[v]='neg'; continue
            ps={2,5}|primes_of(400-v*v) if v<20 else {2,5}
            bad=[p for p in sorted(ps) if not local_ok(A,coef,p)]
            if bad: reasons[v]=f'local{bad}'; continue
            r=any_rep(A,coef)
            reasons[v]='no-int-sol' if r is None else f'box{r}'
        from collections import Counter
        print(f'   miss s={s}: summary {dict(Counter(x.split("[")[0].split("(")[0] for x in reasons.values()))}')
        print('     ',{v:reasons[v] for v in reasons if reasons[v]!='neg'})
