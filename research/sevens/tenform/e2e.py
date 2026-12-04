"""End-to-end reconstruction: n -> 7 nonnegative-index tetrahedral terms, exact check."""
from windows import *
import random, math
from math import isqrt
def roots_mod(c,r):  # smallest w in [0,3r) with Q(w) = c mod r
    for w in range(3*r):
        if (Q(w)-c)%r==0: return w
def rep(F,K):  # find coords with sum k T(x) + sum j e^2 = K
    terms=[('T',k) for k in F[0]]+[('S',j) for j in F[1]]
    def go(i,K,acc):
        t,c=terms[i]
        if i==len(terms)-1:
            if K%c: return None
            m=K//c
            if t=='S':
                e=isqrt(m); return acc+[e] if e*e==m else None
            x=(isqrt(8*m+1)-1)//2; return acc+[x] if T(x)==m else None
        v=0
        while True:
            val=c*(v*v if t=='S' else T(v))
            if val>K: return None
            r_=go(i+1,K-val,acc+[v])
            if r_: return r_
            v+=1
    return go(0,K,[])
def seven(n):
    for b in range(1,40):
        r=3**b
        for nm,F in FORMS.items():
            lo,hi=window(F,b,F[2])
            if not(lo<=n<=hi): continue
            c=C(F,r); w=roots_mod(n-c,r); assert w<2*r
            K=(n-c-Q(w))//r; assert (n-c-Q(w))%r==0 and K>F[2]
            co=rep(F,K); assert co is not None, (nm,K)
            args=[w]; i=0
            for k in F[0]:
                s=k*r; R=(s-1)//2; x=co[i]; i+=1; assert 0<=x<=R; args+=[R+1+x,R-x]
            for j in F[1]:
                R=j*r; e=co[i]; i+=1; assert 0<=e<=R; args+=[R+e,R-e]
            assert sum(Q(a) for a in args)==n and all(a>=0 for a in args) and len(args)==7
            return nm,b,args
    return None
random.seed(1); bad=0
for _ in range(300):
    n=random.randint(423218655,10**11); res=seven(n)
    if res is None: bad+=1
print("failures:",bad); print(seven(98765432123))
