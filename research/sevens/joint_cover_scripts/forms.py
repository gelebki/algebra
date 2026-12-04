# Build T/S forms from Kim's 97 regular diagonal ternary lattices (Kim arXiv 2204.08018 Table 1 minus the
# six irregular daggered entries; regularity: Jones 1928 / Jones-Pall 1940), scaled by d.
# Compute exact gamma, kappa, eps, E and Hensel certificates mod 2^A (A=7) and 3^e (e=6) on K.
import itertools, json, sys
from kim import KIM
from common import *
A2=7; E3=6
def smooth23(x):
    while x%2==0: x//=2
    while x%3==0: x//=3
    return x==1
def classify(coeffs):
    out=[]
    for c in coeffs:
        if c%2==1: out.append(('T',c))
        elif c%8==0: out.append(('S',c//8))
        else: return None
    if all(t=='S' for t,_ in out): return None   # all-S handled separately (lattice = coefficients directly)
    return tuple(sorted(out))
def parity_forced(form):
    Tk=[k for t,k in form if t=='T']
    s=sum(Tk)%8
    for xs in itertools.product(range(4),repeat=len(Tk)):
        if all(x%2 for x in xs): continue
        if sum(k*x*x for k,x in zip(Tk,xs))%8==s: return False
    return True
def lattice(form):
    """(diag lattice, scale s, offset E0): N = s*K + E0 is represented by the lattice."""
    if all(t=='S' for t,k in form): return [k for t,k in form],1,0
    return [k if t=='T' else 8*k for t,k in form], 8, sum(k for t,k in form if t=='T')
def vp(n,p):
    if n==0: return 10**9
    v=0
    while n%p==0: n//=p; v+=1
    return v
def certified_N(a,p,k):
    """residues N mod p^k all of whose lifts are represented by diag(a) over Z_p (Hensel certificate:
    some x with a(x)=N mod p^k and min_i v_p(2 a_i x_i) = v, 2v+1 <= k)."""
    M=p**k; lim=(k-1)//2
    B=[]
    for ai in a:
        d={}
        for x in range(M):
            v=(ai*x*x)%M; t=vp(2*ai*x,p) if x else 10**9
            if t<d.get(v,10**9+1): d[v]=t
        B.append(d)
    AB={}
    for v0,t0 in B[0].items():
        for v1,t1 in B[1].items():
            s=(v0+v1)%M; t=min(t0,t1)
            if t<AB.get(s,10**9+1): AB[s]=t
    good=set()
    for s,t in AB.items():
        for v2,t2 in B[2].items():
            if min(t,t2)<=lim: good.add((s+v2)%M)
    return good
def cert(form,p,e):
    a,s,E0=lattice(form)
    k=e+(3 if (p==2 and s==8) else 0)
    good=certified_N(a,p,k)
    return [K for K in range(p**e) if (s*K+E0)%(p**k) in good]
def build(GMAX, DMAX=600):
    res={}
    for t in KIM:
        if not all(smooth23(c) for c in t): continue
        for d in range(1,DMAX):
            cs=[d*c for c in t]
            if not all(smooth23(c) for c in cs): continue
            f=classify(cs)
            if f and parity_forced(f): res.setdefault(f,(t,d))
            g=tuple(sorted(('S',c) for c in cs))       # all-S form: K = sum c_i e_i^2
            res.setdefault(g,(t,d))
    out=[]
    for f,(t,d) in res.items():
        g=gamma(f)
        if g>GMAX: continue
        out.append(dict(f=[list(x) for x in f],kim=list(t),d=d,g=[g.numerator,g.denominator],
            kap=[kappa(f).numerator,kappa(f).denominator],eps=eps(f),E=Eval(f)))
    out.sort(key=lambda x:Fr(*x['g']))
    for x in out:
        f=tuple(map(tuple,x['f']))
        x['c2']=cert(f,2,A2); x['c3']=cert(f,3,E3)
    return out
if __name__=="__main__":
    G=float(sys.argv[1])
    out=build(G)
    json.dump(out,open('forms.json','w'))
    print(len(out),"forms with gamma <=",G)
    for x in out[:40]:
        print(x['f'],x['kim'],x['d'],"g=%.3f kap=%.3f eps=%d c2=%d/128 c3=%d/729"%(Fr(*x['g']),Fr(*x['kap']),x['eps'],len(x['c2']),len(x['c3'])))
