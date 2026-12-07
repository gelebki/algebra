"""Check: for every m >= 1 and r mod m there are 0 <= u, v < m with F(u) + F(v) == r (mod m), F(u) = Q(6u) = 36u^3 - u.
Also checks the ingredients for p >= 5: |image of f(x) = x^3 - x mod p| >= (p+1)/2, conic count <= p + 2,
and every value has a nonsingular preimage (f'(x) = 3x^2 - 1 != 0)."""
import sys
def F(u,m): return (36*u*u*u-u)%m
def full(m):
    im={F(u,m) for u in range(m)}
    S={(a+b)%m for a in im for b in im}
    return len(S)==m
def primes(n):
    s=[1]*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=[0]*len(s[i*i::i])
    return [i for i in range(n+1) if s[i]]
M=int(sys.argv[1]) if len(sys.argv)>1 else 1500
bad=[m for m in range(1,M+1) if not full(m)]
print(f"sumset of two F-images covers Z/m for all 1 <= m <= {M}: {not bad}", bad[:5])
worst=1e9
for p in primes(3000):
    if p<5: continue
    f=[(x**3-x)%p for x in range(p)]
    im=set(f); conic=sum(1 for x in range(p) for y in range(p) if (x*x+x*y+y*y-1)%p==0) if p<400 else None
    if len(im)<(p+1)//2: print("image too small",p)
    if conic is not None and conic>p+2: print("conic too big",p)
    ns={f[x] for x in range(p) if (3*x*x-1)%p}
    if ns!=im: print("value without nonsingular preimage",p)
    worst=min(worst,len(im)/p)
print("p in [5,3000]: image >= (p+1)/2, conic <= p+2 (p<400), nonsingular preimages: checked; min |im|/p =",round(worst,4))
