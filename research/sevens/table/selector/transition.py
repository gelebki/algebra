"""REPORT25 §3: exact transition a -> a+1 inside a fixed octave of g/h, tested on the regressions and across the
full band at k = 50 (both 4 | n and 4 !| n).
Claims checked (all exact):
 (T1) octave step: for g = 2^u 3^a in [2^e h, 2^(e+1) h), the next scale in the same octave is
      g' = 2^(u-j) 3^(a+1) with j in {1, 2} (j = 1 iff 3g/2 < 2^(e+1) h).
 (T2) roots agree: for each ternary branch s, the CRT root c' mod L' = 3L/2^j satisfies c' == c (mod L/2^j),
      so c' = c + b L/2^j (mod 3L/2^j) with b in {0,1,2}.
 (T3) b is the next ternary digit: b == (t' - t)/3^(a+1) * (2^(u-j+1))^{-1}...  checked as: the residue class of c'
      mod 3^(a+2) is the lift of the branch root, and b is determined by n mod 3^(a+1) alone (given n mod 3^a).
 (T4) the three ternary roots sum to 0 mod 3^(a+1) (Vieta for x^3 - x - 6m over Z_3: no x^2 term).
 (T5) quotient: for an in-window root r, with R2 the 2-adic even root (mod 2^(2k+20)) and m = (r - R2)/2^(u+1) (R2 to precision 2^(2k+20) > 2^(2u)),
      M == 1 + m (1 - 3 R2^2) 3^(-a-1) (mod 2^(u-1))   [exact: Q(R2+y)-Q(R2) = y(3R2^2-1)/6 + y^2(3R2+y)/6]."""
import random
from selector import *
def octave_chain(n):
    k,S=scales(n); h=1<<k
    by={}
    for (a,u) in S:
        g=(1<<u)*3**a
        e=(g.bit_length()-1)-k          # 2^e h <= g < 2^(e+1) h
        by.setdefault(e,[]).append((a,u))
    return k,by
def check(n):
    k,by=octave_chain(n); h=1<<k; bad={}
    def flag(x): bad[x]=bad.get(x,0)+1
    R2=even_root(n,2*k+20)            # 2-adic root to precision > 2u for every u <= k+1
    for e,lst in by.items():
        lst.sort()
        for (a,u),(a2,u2) in zip(lst,lst[1:]):
            if a2!=a+1: flag('T1-gap'); continue
            j=u-u2
            if j not in (1,2): flag('T1'); continue
            g=(1<<u)*3**a; L=6*g; Lj=L>>j
            if a==0: continue
            T=ternary_roots(n,a); T2=ternary_roots(n,a+1); E=even_root(n,u); E2=even_root(n,u2)
            if (T[-1]+T[0]+T[1])%(3**(a+1)): flag('T4')
            for s in (-1,0,1):
                c=crt(E,1<<(u+1),T[s],3**(a+1)); c2=crt(E2,1<<(u2+1),T2[s],3**(a+2))
                if (c2-c)%Lj: flag('T2')
                b=((c2-c)//Lj)%3 if (c2-c)%Lj==0 else None
                # T3: b depends only on the new ternary digit: recompute from T2[s] alone
                # T3: b = (next ternary digit of the branch root, relative to c) * 2^-(u-j+1)  (mod 3)
                assert (T2[s]-c)%(3**(a+1))==0
                bpred=(((T2[s]-c)//3**(a+1))*pow(2,-(u-j+1),3))%3
                if b is None or bpred!=b: flag('T3')
    # T5 on every in-window root
    for (a,u) in scales(n)[1]:
        g=(1<<u)*3**a
        for (s,st,r,M) in shots_at(n,a,u):
            if r is None: continue
            m=(r-R2)
            assert m%(1<<(u+1))==0; m>>=(u+1)
            pred=(1+m*(1-3*R2*R2)*pow(3,-(a+1),1<<(u-1)))%(1<<(u-1))
            if pred!=M%(1<<(u-1)): flag('T5')
    return bad
if __name__=="__main__":
    from regress import n60,n96
    for nm,n in (('k=60',n60),('k=96',n96)): print(nm,"violations:",check(n))
    random.seed(50); k=50; h=1<<k; tot={}; cnt={0:0,1:0}
    for t in range(4000):
        n=random.randrange(h**3,8*h**3)
        if t%2==0: n-=n%4                       # half with 4 | n
        b=check(n); cnt[int(n%4==0)]+=1
        for x,v in b.items(): tot[x]=tot.get(x,0)+v
    print(f"k=50 band: {sum(cnt.values())} targets (4|n: {cnt[1]}, 4!|n: {cnt[0]}); violations {tot}")
