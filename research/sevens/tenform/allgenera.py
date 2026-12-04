"""For each of the ten forms: N = 8K + sum(k) = sum k X^2 + sum 8j Y^2. Genus classes (Kneser neighbours, mass-certified),
spinor partition of the classes, size of the spinor genus of the target form."""
from sage.all__sagemath_modules import *
from sage.quadratic_forms.genera.genus import Genus
from classes import *
from windows import FORMS
from fractions import Fraction
import sys
def mass(G):
    g=Genus(matrix(ZZ,3,3,[x for r in G for x in r])); m=QQ(1)/6
    for sym in g._local_symbols: m*=sym.mass()/sym._standard_mass()
    return Fraction(int(m.numerator()),int(m.denominator()))
def primes_not_dividing(d,cnt):
    out=[];p=3
    while len(out)<cnt:
        if d%p and all(p%q for q in range(2,int(p**.5)+1)): out.append(p)
        p+=2
    return out
for nm,F in FORMS.items():
    diag=[k for k in F[0]]+[8*j for j in F[1]]
    G0=[[diag[0],0,0],[0,diag[1],0],[0,0,diag[2]]]; d=diag[0]*diag[1]*diag[2]
    ps=primes_not_dividing(d,1)
    reps,auts,s,edges=classify(G0,primes=tuple(ps))
    m=mass(G0)
    # spinor partition: classes reachable from class 0 by neighbours at primes in a fixed residue class can still mix;
    # use: same spinor genus  <=> connected via p-neighbour steps with p in the spinor kernel. Detect kernel empirically:
    test=primes_not_dividing(d,8)
    def find(G):
        t=theta(G)
        for i,R in enumerate(reps):
            if theta(R)==t and pari.qfisom(M(R),M(G))!=0: return i
    stay=[]  # primes whose neighbours of class 0 include class 0 (=> kernel-ish)
    comp={0}
    for p in test:
        nb=set(find(N) for N in neighbours(reps[0],p))
        if 0 in nb: stay.append(p); comp|=nb
    # closure of comp under 'stay' primes
    changed=True
    while changed:
        changed=False
        for i in list(comp):
            for p in stay[:2]:
                for N in neighbours(reps[i],p):
                    j=find(N)
                    if j not in comp: comp.add(j); changed=True
    print(f"{nm:12s} N-form {diag} det {d}: classes {len(reps)} sum1/|O|={s} mass={m} ok={s==m}; "
          f"primes keeping spn: {stay}; |spn(L0)| = {len(comp)}", flush=True)
