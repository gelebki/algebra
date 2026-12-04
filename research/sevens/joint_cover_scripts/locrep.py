# Exact p-adic representability of N by a diagonal lattice <a1,a2,a3> (p = 2 or odd p), by the recursion:
# a solution either has a unit-coefficient variable that is a p-adic unit (decided mod p, resp. mod 8 for p=2,
# then Hensel), or all unit-coefficient variables are divisible by p, giving N/p by <L1, p L0, ...>.
import itertools
def vp(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v
def locrep(a,N,p):
    a=list(a)
    if N==0: return True
    while True:
        L0=[i for i in range(len(a)) if a[i]%p]
        if p!=2:
            # primitive solution with some x_i (i in L0) a unit: need x mod p, not all L0-vars 0, sum_{L0} a_i x_i^2 = N mod p
            for xs in itertools.product(range(p),repeat=len(L0)):
                if any(xs) and (sum(a[i]*x*x for i,x in zip(L0,xs))-N)%p==0: return True
        else:
            for xs in itertools.product(range(8),repeat=len(a)):
                if any(xs[i]%2 for i in L0) and (sum(ai*x*x for ai,x in zip(a,xs))-N)%8==0: return True
        # otherwise all L0 variables divisible by p
        if N%p: return False
        if not L0 and all(ai%p==0 for ai in a):
            a=[ai//p for ai in a]; N//=p
            if N%p: 
                # N/p by a/p : continue loop (scaled)
                pass
            # careful: Q(x)=p*Q'(x): N rep by Q iff N/p rep by Q'
            continue
        # x_i = p y_i for i in L0: a_i x_i^2 = p^2 a_i y_i^2 ; divide whole equation by p
        a=[(ai*p if ai%p else ai//p) for ai in a]; N//=p
def locrep_form(f,K,p):
    """K represented by the T/S form f over Z_p (via N = 8K+sum k for T-forms; parity forcing is global)."""
    if all(t=='S' for t,k in f): a=[k for t,k in f]; N=K
    else: a=[k if t=='T' else 8*k for t,k in f]; N=8*K+sum(k for t,k in f if t=='T')
    return locrep(a,N,p)
if __name__=="__main__":
    # check against brute force global representation counts for regular forms (small K) and certificates
    import json, numpy as np
    from fractions import Fraction as Fr
    F=json.load(open('forms.json'))
    B=4000; bad=0
    for x in F[:120]:
        f=tuple(map(tuple,x['f']))
        rep=np.zeros(B+1,bool); vals=[]
        for t,k in f:
            v=[]; m=0
            while True:
                val=k*(m*(m+1)//2 if t=='T' else m*m)
                if val>B: break
                v.append(val); m+=1
            vals.append(np.array(v))
        s=np.add.outer(np.add.outer(vals[0],vals[1]).ravel(),vals[2]).ravel(); s=s[s<=B]; rep[s]=True
        c2=set(x['c2']); c3=set(x['c3'])
        for K in range(B+1):
            loc=locrep_form(f,K,2) and locrep_form(f,K,3)
            if loc!=rep[K]: bad+=1; print("MISMATCH",f,K,loc,rep[K]); break
            if (K%128 in c2 and K%729 in c3) and not loc: print("CERT WRONG",f,K); bad+=1; break
    print("checked 120 forms, K<=%d, mismatches:"%B,bad)
