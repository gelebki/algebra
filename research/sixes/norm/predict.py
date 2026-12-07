"""Compare the class counts of candidate quotients M mod p with the curve-count law
   P(M == r mod p) = #{(x,y) mod p : Q(x)+Q(y) == n - 4Q(h) - h r} / p^2   (p >= 5, Q periodic mod p).
Reads candidate M values via ./corridor-like enumeration reimplemented here (room scale)."""
import sys, math, subprocess
def Q(x): return (x**3-x)//6
def lift(R,e):
    u=0
    for i in range(e):
        m=1<<(i+1)
        if (Q(2*u)-R)%m: u+=1<<i
    return u
def room(n):
    best=None
    for e in range(5,21):
        h=1<<e
        if 2*h**3-h<=n: best=e
    return best
def cands(n,lam=1.0):
    e=room(n); h=1<<e; base=n-4*Q(h); Mx=int(lam*h*h); out=[]
    a=0
    while Q(a)<=base:
        R=base-Q(a); b=2*lift(R%h,e)
        need=R-h*Mx
        if need>0:
            bm=int(round((6*need)**(1/3)))-2
            if bm>b: b+=((bm-b)//(2*h))*2*h
        while Q(b)<=R:
            M=(R-Q(b))//h
            if 0<M<=Mx: out.append(M)
            b+=2*h
        a+=1
    return e,h,out
n=int(sys.argv[1]); e,h,Ms=cands(n); N=len(Ms)
print(f"n={n} h=2^{e} N={N}")
for p in map(int,sys.argv[2:]):
    cnt=[0]*p
    for M in Ms: cnt[M%p]+=1
    nq=[Q(x)%p for x in range(p)]
    pairs=[0]*p
    for x in nq:
        for y in nq: pairs[(x+y)%p]+=1
    base=(n-4*Q(h))%p
    pred=[N*pairs[(base-h*r)%p]/p**2 for r in range(p)]
    chi=sum((cnt[r]-pred[r])**2/pred[r] for r in range(p) if pred[r]>0)
    zero=[r for r in range(p) if pred[r]==0]
    print(f" p={p}: obs {cnt}\n        pred {[round(x) for x in pred]}  chi2={chi:.1f} (dof {p-1}); classes with curve count 0: {zero}, observed there: {[cnt[r] for r in zero]}")

# composite moduli: product law over prime factors (p >= 5)
def law(p,n,h):
    nq=[Q(x)%p for x in range(p)]; pairs=[0]*p
    for x in nq:
        for y in nq: pairs[(x+y)%p]+=1
    base=(n-4*Q(h))%p
    return [pairs[(base-h*r)%p]/p**2 for r in range(p)]
import itertools
for ps in [(7,11),(7,11,19),(7,11,19,23)]:
    d=1
    for p in ps: d*=p
    laws={p:law(p,n,h) for p in ps}
    cnt={}
    for M in Ms: cnt[M%d]=cnt.get(M%d,0)+1
    chi=0; dof=0; maxdev=0
    for r in range(d):
        pr=N
        for p in ps: pr*=laws[p][r%p]
        o=cnt.get(r,0)
        if pr>0: chi+=(o-pr)**2/pr; dof+=1
        maxdev=max(maxdev,abs(o-pr)/max(pr,1e-9)**0.5)
    print(f" d={d} ({'*'.join(map(str,ps))}): N/d={N/d:.2f} chi2/dof={chi/(dof-1):.2f} max |obs-pred|/sqrt(pred)={maxdev:.1f}")
