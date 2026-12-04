# V_n: Q(u)+Q(v)+Q(w) = n mod p.  Vhat(h) = sum_{x in V} e(h.x/p).  Report #V - p^2, max_{h!=0}|Vhat|/p, argmax structure.
import numpy as np, sys
def Q(t): return (t**3-t)//6
def analyse(p,n):
    q=np.array([Q(t)%p for t in range(p)])
    # indicator via conv: V = {(u,v,w): q[u]+q[v]+q[w] = n}
    s=(q[:,None,None]+q[None,:,None]+q[None,None,:])%p
    ind=(s==n%p).astype(float)
    F=np.fft.fftn(ind); A=np.abs(F); N=A[0,0,0]; A[0,0,0]=0
    i=np.unravel_index(np.argmax(A),A.shape)
    return int(round(N)), A.max()/p, i
for p in [37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]:
    inv=lambda a: pow(a,-1,p)
    # singular n: 27 n^2 = 1 or 243 n^2 = 1
    sing=[n for n in range(p) if (27*n*n-1)%p==0 or (243*n*n-1)%p==0]
    rows=[]
    worst=(0,None,None)
    for n in range(p):
        N,m,i=analyse(p,n)
        if m>worst[0]: worst=(m,n,i)
        if n in sing: rows.append((n,N-p*p,round(m,2)))
    gen=[analyse(p,n) for n in [1,2]]
    print(f"p={p}: worst max|Vhat|/p over all n = {worst[0]:.2f} (n={worst[1]}, h={worst[2]}); singular n (n, #V-p^2, max/p): {rows}; generic #V-p^2: {[g[0]-p*p for g in gen]}")
    sys.stdout.flush()
