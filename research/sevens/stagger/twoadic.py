# 2-adic density: for r odd (class mod 16), d in {+1,-1}, N mod 2^k: fraction of (w,z) in (Z/2^m)^2 with
# K = (N - Q(w) - (r+d) z^2)/r having 2-adically admissible shape (K = 0 or odd part = 1 mod 4).
# Exact to precision: we use w,z mod 2^m and N mod 2^m, and declare "undecided" if K = 0 mod 2^(m-3).
def Q(w): return (w**3-w)//6
m=11; M=1<<m
import itertools
def dens(r,d,N):
    good=und=0; tot=0
    # Q(w) mod 2^m depends on w mod 2^(m+1)
    for w in range(2*M):
        qw=Q(w)%M
        for z in range(M//2 if False else 64):   # z^2 mod 2^m depends on z mod 2^(m-1); sample z mod 64 is enough for 2-adic val pattern up to v<=5? use full below
            pass
    return None
# faster exact: distribution of A = Q(w) mod 2^m over w mod 2^(m+1), and B = z^2 mod 2^m over z mod 2^(m-1)
from collections import Counter
CA=Counter(Q(w)%M for w in range(2*M)); CB=Counter((z*z)%M for z in range(M//2))
def ok(K):
    if K%M==0: return None
    while K%2==0: K//=2
    return K%4==1
def density(rr,d,N):
    rinv=pow(rr,-1,M); g=u=0; T=sum(CA.values())*sum(CB.values())
    for a,ca in CA.items():
        for b,cb in CB.items():
            K=((N-a-(rr+d)*b)*rinv)%M
            o=ok(K) if K>=0 else None
            # K defined mod 2^m: valuation reliable if v< m-2
            if K==0 or (K & ((1<<(m-3))-1))==0: u+=ca*cb
            elif o: g+=ca*cb
    return g/T,u/T
for rc in [1,3,5,7]:
    for d in [1,-1]:
        vals=[density(rc,d,N) for N in range(0,64)]
        mn=min(v[0] for v in vals); arg=min(range(64),key=lambda i:vals[i][0])
        print(f"r=={rc} mod 8, d={d:+d}: min over N mod 64 of 2-adic good density = {mn:.4f} (N={arg}), max = {max(v[0] for v in vals):.4f}, undecided<= {max(v[1] for v in vals):.4f}")
