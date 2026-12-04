# Surface V_p: Q(w) + 2Q(c) + c z^2 = n (mod p).  Check #V(F_p) and max_{h != 0} |Vhat(h)| / p, and how many h exceed 3p.
import numpy as np, cmath, math
def Q(w): return (w**3-w)//6
for p in [5,7,11,13,17,19,23,29,31]:
    res={}
    for n in [1,2,5]:
        roots=[[] for _ in range(p)]
        for w in range(p): roots[Q(w)%p].append(w)
        # F[c,z,h1] = sum_{w root of Q(w)=t(c,z)} e(h1 w/p)
        om=np.exp(2j*np.pi*np.arange(p)/p)
        G=np.zeros((p,p,p),dtype=complex)  # indexed [h1,c,z]
        for c in range(p):
            for z in range(p):
                t=(n-2*Q(c)-c*z*z)%p
                for w in roots[t]: G[:,c,z]+=om[(np.arange(p)*w)%p]
        # Vhat(h1,h2,h3) = sum_{c,z} G[h1,c,z] e((h2 c + h3 z)/p): 2D DFT over (c,z) (sign convention irrelevant for abs)
        Vh=np.fft.fft2(G,axes=(1,2))
        A=np.abs(Vh); npts=A[0,0,0].real
        A[0,0,0]=0
        res[n]=(round(npts),round(A.max()/p,2),int((A>3*p).sum()),int((A>1.5*p**1.5).sum()))
    print(p,"  n: (#V, max|Vhat|/p over h!=0, #h with |Vhat|>3p, #h with |Vhat|>1.5p^1.5) ->",res)
