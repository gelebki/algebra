# For p = 3 mod 4: worst-case probability that p | K over (w,z) mod p, where rK = N - Q(w) - e z^2, e != 0 mod p (p != r).
# Bound: count = p + sum_w chi(e(N-Q(w))) <= p + 2 sqrt p + 1. Report max ratio and product of (1-worst)/(1-1/p) over p<=P.
from math import sqrt, log
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
prod=1.0
for p in primes(400):
    if p%4!=3: continue
    inv6=pow(6,-1,p) if p>3 else None
    Qv=[((w*w*w-w)//6)%p for w in range(p*(3 if p==3 else 1))]  # Q mod p has period p for p>3, 3p for p=3 ... use w mod 9 for p=3
    if p==3: Qv=[((w*w*w-w)//6)%3 for w in range(9)]
    sqc=[0]*p
    for z in range(p): sqc[z*z%p]+=1
    worst=0; arg=None
    for e in range(1,p):
        for N in range(p):
            cnt=sum(sqc[((N-q)*pow(e,-1,p))%p] for q in Qv)
            pr=cnt/(len(Qv)*p)
            if pr>worst: worst,arg=pr,(N,e)
    # also e = 0 mod p (p | r+d): K = 0 mod p iff Q(w)=N
    worst0=max(sum(1 for q in Qv if q==N)/len(Qv) for N in range(p))
    prod*=(1-worst)/(1-1/p)
    if p<60 or p>380: print(f"p={p}: worst P(p|K)={worst:.4f} vs 1/p={1/p:.4f}  (bound (p+2sqrt p+1)/p^2={(p+2*sqrt(p)+1)/p/p:.4f});  if p|r+d: {worst0:.4f}; running ratio product={prod:.4f}")
