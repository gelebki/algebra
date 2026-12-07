"""Exact local analysis of  M = A d1^2 + B d2^2 + C d3^2,  d_k == D_k (mod 2), (A,B,C) = (D1,D2,D3).

Claims checked by exhaustive residue computation:
 (2) If some D_k is odd, the values mod 2^K (K<=10) are exactly the class M == sum_{D odd} D (mod 8).
     The identity 24(n-Q(x)) - sum(D^3-4D) = 3M forces that class, so there is no 2-adic obstruction.
     If all D_k are even (D = 2m): M = 8 * sum m_k e_k^2, i.e. the plain form <m1,m2,m3> at 2.
 (p) Odd p: parity is invisible; M must be represented by <A,B,C> over Z_p. rule() below is the exact
     recursive criterion (Jordan splitting); it is compared with solvability mod p^K for v(M) small.
"""
import itertools, sys
def v(x,p):
    if x==0: return 99
    k=0
    while x%p==0: x//=p; k+=1
    return k
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def rule(a,M,p,depth=0):
    """Is M (nonzero) represented by sum a_i w_i^2 over Z_p, p odd?"""
    if M==0: return True
    a=[x for x in a if x!=0]
    if not a: return False
    while min(v(x,p) for x in a)>=1:
        if M%p: return False
        a=[x//p for x in a]; M//=p
    U=[x for x in a if v(x,p)==0]; P=[x for x in a if v(x,p)>0]
    if len(U)>=3: return True
    if len(U)==2:
        if leg(-U[0]*U[1],p)==1: return True
        if M%p: return True
        return rule([p*p*U[0],p*p*U[1]]+P,M,p,depth+1)
    # len(U)==1
    if M%p: return leg(M,p)==leg(U[0],p)
    return rule([p*p*U[0]]+P,M,p,depth+1)
def values_mod(coefs,mod,dom=None):
    S={0}
    for c in coefs:
        sq={(c*w*w)%mod for w in (dom(c) if dom else range(mod))}
        S={(s+t)%mod for s in S for t in sq}
    return S
def check_odd(p,K,coefrange):
    mod=p**K; bad=0; tot=0
    for a in itertools.product(coefrange,repeat=3):
        if a[0]>a[1] or a[1]>a[2]: continue
        if max(v(x,p) for x in a)>2: continue
        S=values_mod(a,mod)
        for M in range(1,mod):
            if v(M,p)+max(v(x,p) for x in a)+2>K: continue
            tot+=1
            if (M in S)!=rule(list(a),M,p): bad+=1; print("MISMATCH",p,a,M)
    print(f"p={p} K={K}: {tot} (coefficients, M) cases compared, {bad} mismatches")
def check_two(K):
    mod=2**K; bad=0; tot=0
    for D in itertools.product(range(1,17),repeat=3):
        if D[0]>D[1] or D[1]>D[2] or all(x%2==0 for x in D): continue
        S={0}
        for c in D:
            sq={(c*w*w)%mod for w in range(c%2,mod,2)}
            S={(s+t)%mod for s in S for t in sq}
        cls=sum(x for x in D if x%2)%8
        want={M for M in range(mod) if M%8==cls}
        tot+=1
        if S!=want: bad+=1; print("2-adic MISMATCH",D)
    print(f"2-adic, some D odd, K={K}: {tot} coefficient triples, {bad} mismatches")
if __name__=="__main__":
    check_two(9)
    check_odd(3,5,range(1,28))
    check_odd(5,4,range(1,26))
    check_odd(7,3,range(1,50))
