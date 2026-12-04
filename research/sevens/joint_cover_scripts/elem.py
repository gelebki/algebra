# Task 4: which Kim regular diagonal forms <a,b,c> have representation criteria derivable elementarily from
# Legendre's three-square theorem by the "sublattice + signed-permutation" argument:
#   find c and pairwise orthogonal u1,u2,u3 in Z^3 with |u_i|^2 = c*a_i, so c*L ~ L' = span(u) subset Z^3, index m;
#   if for EVERY v in Z^3 with |v|^2 = c*N (N in a residue class R mod m) some signed permutation maps v into L'
#   (a condition on v mod m), then: N in R and c*N not of the form 4^a(8b+7)  ==>  N represented by L.
# We report, for each form, whether these classes (plus Legendre) already give ALL N locally represented by L (N<=Nmax).
import itertools, math, sys
from kim import KIM
from locrep import locrep
def vecs(nn):
    out=[]; R=math.isqrt(nn)
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            z2=nn-x*x-y*y
            if z2<0: continue
            z=math.isqrt(z2)
            if z*z==z2:
                out.append((x,y,z))
                if z: out.append((x,y,-z))
    return out
def dot(u,v): return sum(a*b for a,b in zip(u,v))
SP=[]
for p in itertools.permutations(range(3)):
    for s in itertools.product((1,-1),repeat=3): SP.append((p,s))
def embed(a,c):
    V=[vecs(c*ai) for ai in a]
    if not all(V): return None
    for u1 in V[0]:
        for u2 in V[1]:
            if dot(u1,u2): continue
            for u3 in V[2]:
                if dot(u1,u3) or dot(u2,u3): continue
                return (u1,u2,u3)
    return None
def sum3(N):
    if N==0: return True
    while N%4==0: N//=4
    return N%8!=7
def analyse(a,cmax=16,mmax=64,Nmax=3000):
    for c in range(1,cmax+1):
        d=c**3*a[0]*a[1]*a[2]; m=math.isqrt(d)
        if m*m!=d or m>mmax: continue
        U=embed(a,c)
        if not U: continue
        S=set()
        for xs in itertools.product(range(m),repeat=3):
            S.add(tuple(sum(x*u[k] for x,u in zip(xs,U))%m for k in range(3)))
        good={}
        for v in itertools.product(range(m),repeat=3):
            nu=sum(x*x for x in v)%m
            ok=any(tuple((s[k]*v[p[k]])%m for k in range(3)) in S for p,s in SP)
            good[nu]=good.get(nu,True) and ok
        # compare with exact local representation for N<=Nmax
        miss=0; tot=0
        for N in range(1,Nmax+1):
            if not (locrep(a,N,2) and all(locrep(a,N,p) for p in (3,5,7))): continue
            tot+=1
            if not (sum3(c*N) and good.get((c*N)%m,False)): miss+=1
        return dict(c=c,m=m,U=U,locrep=tot,not_covered=miss)
    return None
res=[]
for a in KIM:
    r=analyse(a)
    res.append((a,r))
    print(a, r if r is None else ("c=%d m=%d  locally-rep N<=3000: %d, not covered by elementary criterion: %d  %s"%(r['c'],r['m'],r['locrep'],r['not_covered'],"FULLY ELEMENTARY" if r['not_covered']==0 else "")),flush=True)
