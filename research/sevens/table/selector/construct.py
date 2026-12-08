"""REPORT25 §4: explicit COMPLETE misses of the one-row selector (every allowed (a, u), every branch) at a given k.
Free data of a target: its size nu = n/h^3, the 2-adic even root R2 (n mod 2^(k+1) <-> R2 mod 2^(k+2)), and the
ternary root rho of branch 0 (n mod 3^a <-> rho mod 3^(a+1)); the other two branch roots are tied to rho (T4).
Level a of the selector reads rho mod 3^(a+1): the new ternary digit at position a.  Depth-first search over that
digit (3 choices per level) keeps every level a miss; n is rebuilt by CRT at each step and centred at nu*h^3.
The final n is RE-VERIFIED from scratch with selector.select (all levels), so the search is only a generator.
Usage: construct.py k [nu_num/nu_den] [seed]"""
import sys, random
from fractions import Fraction as Fr
from selector import *
sys.setrecursionlimit(10000)
def level_misses(n,a,k):
    h=1<<k
    for (aa,u) in scales(n)[1]:
        if aa!=a: continue
        for (s,st,r,M) in shots_at(n,a,u):
            if st=='pass': return False
    return True
def build(k,nu,R2,rho,a):
    """n with Q(n) data: n == Q(R2) mod 2^(k+1), n == Q(rho) mod 3^a, n closest to nu h^3"""
    h=1<<k; m2=1<<(k+1); m3=3**a
    c=crt(Q(R2)%m2,m2,Q(rho)%m3,m3) if a>0 else Q(R2)%m2
    M=m2*m3; target=int(nu*h**3)
    return target-((target-c)%M)
def search(k,nu,R2):
    h=1<<k; amax=max(a for a,u in scales(int(nu*h**3))[1])
    path=[]
    def rec(a,rho):
        n=build(k,nu,R2,rho,a)
        if not level_misses(n,a,k): return None
        if a==amax: return n
        for d in (0,1,2):
            res=rec(a+1,rho+d*3**(a+1))
            if res is not None: return res
        return None
    return rec(0,0), amax
if __name__=="__main__":
    k=int(sys.argv[1]); nu=Fr(sys.argv[2]) if len(sys.argv)>2 else Fr(27,20); seed=int(sys.argv[3]) if len(sys.argv)>3 else 1
    random.seed(seed); h=1<<k
    for attempt in range(200):
        R2=2*random.randrange(1<<(k+1))
        n,amax=search(k,nu,R2)
        if n is None: continue
        kk,lv,first=select(n)
        ok = kk==k and first is None
        print(f"k={k}: COMPLETE MISS found (attempt {attempt}), levels a=0..{amax}, re-verified: {ok}")
        from collections import Counter
        c=Counter(x[2] for a in lv for x in lv[a])
        print(f"   shots: {dict(c)};  nu = {float(Fr(n,h**3)):.6f}, n mod 4 = {n%4}\n   n = {n}")
        break
    else: print(f"k={k}: no complete miss found in 200 attempts")
