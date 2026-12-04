# (1) test case r=13, delta=+1, p=7, n=0 mod 7; (2) per-r local factor rho_r(p)/p^2 vs formula; (3) surface count over (r,w,z) mod p.
def Q(w): return (w**3-w)//6
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def rho(r,d,n,p):   # #{(w,z) mod p : Q(w)+(r+d)z^2+r^2(r+d) = n}
    e=(r+d)%p; c=(n-r*r*(r+d))%p
    return sum(1 for w in range(p) for z in range(p) if (Q(w)+e*z*z-c)%p==0)
print("test r=13,d=+1,p=7,n=0:", rho(13,1,0,7),"/49 =",rho(13,1,0,7)/49)
# formula check: rho = p + chi(e) * sum_w chi(c-Q(w)) if e!=0 ; = p*#{w:Q(w)=c} if e=0
import random
for p in [5,7,11,13,23,31]:
    for _ in range(20):
        r=random.randrange(1,10**4); d=random.choice([1,-1]); n=random.randrange(10**9)
        e=(r+d)%p; c=(n-r*r*(r+d))%p
        f = p+leg(e,p)*sum(leg(c-Q(w),p) for w in range(p)) if e else p*sum(1 for w in range(p) if (Q(w)-c)%p==0)
        assert f==rho(r,d,n,p)
print("formula rho_r(p) = p + chi(r+d) sum_w chi(c_r - Q(w))  [and p*#{Q(w)=n} if p | r+d] verified")
# surface: T = sum_{e!=0} sum_w chi(e (n - e(e-d)^2 - Q(w)))  ; #S = p(p-1)+p*nu(n)+T
worst={}
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]:
    mx=0
    for d in (1,-1):
        for n in range(p):
            T=sum(leg(e*(n-e*(e-d)**2-Q(w)),p) for e in range(1,p) for w in range(p))
            fib=sum(abs(sum(leg(e*(n-e*(e-d)**2-Q(w)),p) for w in range(p))) for e in range(1,p))
            mx=max(mx,abs(T)/p)
    worst[p]=mx
print("max_{n,d} |T|/p  (surface character sum, complete):", {p:round(v,2) for p,v in worst.items()})
