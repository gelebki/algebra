import sys
from sympy import factorint
def Q(w): return (w**3-w)//6
def s2(K):
    if K==0: return True
    for p,e in factorint(K).items():
        if p%4==3 and e%2: return False
    return True
def cands(n,r):
    N=n-r*r*(r+1); out=[]
    sq={}
    for z in range((r-1)//2+1): sq.setdefault(z*z%r,z)
    for w in range(r):
        a=(N-Q(w))%r
        if a in sq:
            z=sq[a]; K=(N-Q(w)-(r+1)*z*z)//r; out.append((w,z,K))
    return N,out
for r,n in [(103,1585009),(107,1742989),(43,113137),(83,812141)]:
    N,c=cands(n,r); Ks=sorted(set(k for _,_,k in c))
    print(f"r={r} n={n} N={N} N/r^3={N/r**3:.4f} #cand={len(c)} distinct={len(Ks)}")
    print("  K mod 4 counts:",[sum(1 for k in Ks if k%4==j) for j in range(4)])
    bad=[]
    for k in Ks:
        f=factorint(k) if k>1 else {}
        odd3=[p for p,e in f.items() if p%4==3 and e%2]
        bad.append((k,odd3))
    print("  witnesses (K: odd-power 3mod4 primes):",bad[:40])
