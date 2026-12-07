"""Local-global gap for the pair form at one band.  For random (choice, target) pairs with h=H, j=0,
q in {-1,0,1}, a1, u in the window, compute
  M = (24(n-Q(x)) - sum(D^3-4D))/3,
  loc  : M is represented over every Z_p (rule() from local_tern.py, plus 2-adic check),
  glob : M = sum D_k d_k^2 with d_k == D_k (mod 2), any size,
  win  : the same with |a_k|+|d_k| <= 2r (the band window).
Usage: python3 gap.py H samples seed"""
import random, sys, math
from local_tern import rule, v
def Q(x): return (x**3-x)//6
def primes_of(n):
    n=abs(n); ps=set(); p=2
    while p*p<=n:
        while n%p==0: ps.add(p); n//=p
        p+=1
    if n>1: ps.add(n)
    return ps
def two_adic(D,M):
    if any(x%2 for x in D): return True       # proved: no 2-adic obstruction
    m=[x//2 for x in D]; N=M//8; K=v(N,2)+6 if N else 6; mod=2**K
    S={0}
    for c in m: S={(s+c*w*w)%mod for s in S for w in range(mod)}
    return N%mod in S
def main():
    H=int(sys.argv[1]); ns=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    h=H; j=0; r=math.ceil(2*math.sqrt(h)); lo=7*Q(H+1); L=7*(Q(H+2)-Q(H+1))
    cnt=dict(tot=0,loc=0,glob=0,win=0)
    while cnt['tot']<ns:
        q=random.choice([-1,0,1]); a1=random.randint(-2*r,2*r); a2=q-a1; u=random.randint(-r,r); a3=j-q-u
        if abs(a2)>2*r or abs(a3)>2*r: continue
        a=[a1,a2,a3]; D=[2*h+x for x in a]; x=h+u
        n=lo+random.randrange(L)
        t=24*(n-Q(x))-sum(d**3-4*d for d in D)
        if t<0: continue
        M=t//3; cnt['tot']+=1
        ok=two_adic(D,M) and all(rule(D,M,p) for p in primes_of(3*D[0]*D[1]*D[2]) if p>2)
        cnt['loc']+=ok
        g=w=False
        for d1 in range(D[0]%2, math.isqrt(M//D[0])+1, 2):
            R1=M-D[0]*d1*d1
            for d2 in range(D[1]%2, math.isqrt(R1//D[1])+1, 2):
                R2=R1-D[1]*d2*d2
                if R2%D[2]: continue
                s=R2//D[2]; d3=math.isqrt(s)
                if d3*d3==s and d3%2==D[2]%2:
                    g=True
                    if abs(a1)+d1<=2*r and abs(a2)+d2<=2*r and abs(a3)+d3<=2*r: w=True
        cnt['glob']+=g; cnt['win']+=w
        assert not g or ok
    print(f"H={H} r={r} samples={cnt['tot']}: locally soluble {cnt['loc']/cnt['tot']:.3f}, "
          f"integral (any size) {cnt['glob']/cnt['tot']:.4f}, integral in window {cnt['win']/cnt['tot']:.4f}")
main()
