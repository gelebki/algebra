# Free third centre: n = Q(w) + 4Q(r) + 2Q(c) + r(x^2+y^2) + c z^2, x,y<=r, z<=c  (Lean: seven_of_centres).
# For one prime r: enumerate (w,c,z) with Q(w)+2Q(c)+c z^2 = n - 4Q(r) (mod r), 0<=K<=r^2, z<=c. Report family size, multiplicity, successes.
import sys, random
from math import isqrt
from collections import Counter
def Q(w): return (w**3-w)//6
def s2(K):
    if K==0: return True
    k=K
    while k%2==0: k//=2
    p=3
    while p*p<=k:
        e=0
        while k%p==0: k//=p; e+=1
        if p%4==3 and e%2: return False
        p+=2
    return k%4!=3
n=int(sys.argv[1]); r=int(sys.argv[2])
assert r%3!=0
N=n-4*Q(r); cnt=0; Ks=Counter(); ok=0; ex=None
wmax=0
while Q(wmax+1)<=N: wmax+=1
for c in range(0,2*r):
    base=N-2*Q(c)
    if base<0: break
    for z in range(0,c+1):
        b=base-c*z*z
        if b<0: break
        # w with Q(w) <= b, b-Q(w) in [0, r^3], r | b-Q(w)
        for w in range(0,wmax+1):
            t=b-Q(w)
            if t<0: break
            if t>r**3 or t%r: continue
            K=t//r; cnt+=1; Ks[K]+=1
            if s2(K):
                ok+=1
                if ex is None:
                    x=next(x for x in range(isqrt(K)+1) if isqrt(K-x*x)**2==K-x*x); y=isqrt(K-x*x)
                    assert x<=r and y<=r and n==Q(w)+4*Q(r)+2*Q(c)+r*(x*x+y*y)+c*z*z; ex=(w,c,z,x,y)
print(f"n={n} r={r}: triples={cnt} (~{cnt/r**2:.3f} r^2), distinct K={len(Ks)}, max mult={max(Ks.values())}, successes={ok}, example (w,c,z,x,y)={ex}")
