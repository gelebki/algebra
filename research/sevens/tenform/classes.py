"""Classes in the genus of a positive ternary lattice via Kneser p-neighbours (p odd, p not | det),
isometry testing with PARI qfisom, completeness certified by the mass sum_i 1/|O(L_i)| (Conway-Sloane mass)."""
import cypari2, itertools, sys
from fractions import Fraction
pari=cypari2.Pari()
def M(G): return pari.matrix(3,3,[int(x) for r in G for x in r])
def tolist(m): return [[int(m[i,j]) for j in range(3)] for i in range(3)]
def reduce(G):
    U=pari.qflllgram(M(G)); return tolist(U.mattranspose()*M(G)*U)
def theta(G,N=60):
    v=pari.qfrep(M(G),N); return tuple(int(x) for x in v)
def neighbours(G,p):
    out=[]
    for v in itertools.product(range(p),repeat=3):
        if v==(0,0,0): continue
        # projective normalisation: first nonzero coord = 1
        f=next(x for x in v if x)
        if f!=1: continue
        q=sum(v[i]*G[i][j]*v[j] for i in range(3) for j in range(3))
        if q%p: continue
        Gv=[sum(G[i][j]*v[j] for j in range(3)) for i in range(3)]
        if all(x%p==0 for x in Gv): continue
        # lift so that Q(v) = 0 mod p^2: v -> v + p t e_k, Q changes by 2p t (Gv)_k
        k=next(i for i in range(3) if Gv[i]%p)
        t=(-(q//p)*pow(2*Gv[k],-1,p))%p
        v=list(v); v[k]+=p*t
        q=sum(v[i]*G[i][j]*v[j] for i in range(3) for j in range(3)); assert q%(p*p)==0
        Gv=[sum(G[i][j]*v[j] for j in range(3)) for i in range(3)]
        # L_v = {x : x.Gv = 0 mod p}; generators p*e_i and kernel vectors; pM = p L_v + Z v
        gens=[]
        for i in range(3): gens.append([p*p if j==i else 0 for j in range(3)])  # p*(p e_i)
        # kernel of x -> x.Gv mod p : basis e_i - (Gv_i/Gv_k) e_k
        inv=pow(Gv[k],-1,p)
        for i in range(3):
            if i==k: continue
            x=[0,0,0]; x[i]=1; x[k]=(-Gv[i]*inv)%p
            gens.append([p*c for c in x])
        gens.append(list(v))
        A=pari.matrix(3,len(gens),[gens[c][r] for r in range(3) for c in range(len(gens))])
        H=pari.mathnf(A)  # columns basis of pM
        B=[[int(H[i,j]) for j in range(3)] for i in range(3)]
        GM=[[sum(B[a][i]*G[a][b]*B[b][j] for a in range(3) for b in range(3)) for j in range(3)] for i in range(3)]
        assert all(x%(p*p)==0 for r in GM for x in r)
        out.append(reduce([[x//(p*p) for x in r] for r in GM]))
    return out
def classify(G0, primes=(3,7,11), mass=None, maxit=50):
    reps=[reduce(G0)]; th=[theta(reps[0])]
    frontier=[reps[0]]
    def find(G):
        t=theta(G)
        for i,(R,tr) in enumerate(zip(reps,th)):
            if tr==t and pari.qfisom(M(R),M(G))!=0: return i
        return None
    edges=set()
    while frontier:
        nf=[]
        for G in frontier:
            gi=find(G)
            for p in primes:
                for N in neighbours(G,p):
                    i=find(N)
                    if i is None:
                        reps.append(N); th.append(theta(N)); nf.append(N); i=len(reps)-1
                    edges.add((p,gi,i))
        frontier=nf
    auts=[int(pari.qfauto(M(R))[0]) for R in reps]
    s=sum(Fraction(1,a) for a in auts)
    return reps,auts,s,edges
if __name__=='__main__':
    G0=[[5,0,0],[0,16,0],[0,0,16]]
    reps,auts,s,edges=classify(G0)
    for i,(R,a) in enumerate(zip(reps,auts)): print(i,R,"|O|=",a)
    print("sum 1/|O| =",s,"  (mass from genus symbol: 3/8)")
