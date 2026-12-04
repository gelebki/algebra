# Adversarial digit-by-digit search for n with NO option whose K is exactly locally represented
# (all scales, all forms in the list, all roots, all lifts).  Final candidates are re-verified by ./mcx.
import sys, random, subprocess
from common import *
from evaln import icbrt
from locrep import locrep
sys.setrecursionlimit(10000)
def loadtxt(path):
    F=[]
    for line in open(path):
        v=list(map(int,line.split()))
        f=tuple((('T' if v[2*i]==1 else 'S'),v[2*i+1]) for i in range(3))
        if all(t=='S' for t,k in f): a=[k for t,k in f]; s,E0=1,0
        else: a=[k if t=='T' else 8*k for t,k in f]; s,E0=8,sum(k for t,k in f if t=='T')
        ps=set([2]); m=a[0]*a[1]*a[2]
        q=3
        while m%2==0: m//=2
        while m>1:
            while m%q==0: ps.add(q); m//=q
            q+=2
        F.append((f,a,s,E0,sorted(ps)))
    return F
def scale_ok_count(n,b,F,om):
    """number of exactly-locally-represented options at scale b (om = roots mod >= 3^(b+1))."""
    r=3**b; cnt=0
    rho=[w%r for w in om]
    for f,a,s,E0,ps in F:
        C=const(f,r); N=n-C
        if N<0: continue
        cp=cap(f,r)
        wlo=max(0,icbrt(6*max(N-cp*r,0))-2); whi=icbrt(6*N)+2
        for j in range(3):
            w=rho[j]
            if w<wlo: w+=((wlo-w)//r)*r
            while w<=whi:
                D=N-Q(w)
                if D%r==0:
                    K=D//r
                    if 0<=K<=cp and all(locrep(a,s*K+E0,p) for p in ps): return 1
                w+=r
    return 0
def search(F,lam,B,seed,P2=2**8*5**3*7**2,DEP=10,maxnodes=200000):
    random.seed(seed)
    target=int(lam*27**B)
    bmax=0
    while 27**(bmax+1)<=48*target: bmax+=1
    L=bmax+DEP+2
    M3=3**L
    assert M3*P2*1000<target, "modulus too large"
    n0=target+random.randrange(M3*P2)
    nodes=[0]
    def mk(low):  # n with n = low mod 3^l (l = current), n = c2 mod P2, near target; extend low arbitrarily (zeros)
        # n = n0 + P2*delta, delta chosen so that n = low mod 3^L
        delta=((low-n0)*pow(P2,-1,M3))%M3
        return n0+P2*delta
    def rec(l,low):
        nodes[0]+=1
        if nodes[0]>maxnodes: return None
        # scale b = l-DEP is now determined (digits < l fixed)
        b=l-DEP
        if b>=1:
            n=mk(low)
            om=roots3(n,b+3)
            if scale_ok_count(n,b,F,om): return None
            if b>=bmax: return n
        digs=[0,1,2]; random.shuffle(digs)
        for d in digs:
            res=rec(l+1,low+d*3**l)
            if res is not None: return res
        return None
    n=rec(0,0)
    return n,nodes[0]
if __name__=="__main__":
    F=loadtxt(sys.argv[1]); lam=float(sys.argv[2]); B=int(sys.argv[3])
    for seed in range(int(sys.argv[4]),int(sys.argv[5])):
        n,nodes=search(F,lam,B,seed)
        if n:
            out=subprocess.check_output(['./mcx',sys.argv[1],str(n)]).decode().split()
            print("seed",seed,"FOUND n=",n,"nodes",nodes,"mcx exact (options, window options):",out,flush=True)
        else: print("seed",seed,"none, nodes",nodes,flush=True)
