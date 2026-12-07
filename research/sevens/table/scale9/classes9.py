"""Exact class table for the REPORT18 subcell (M122 == 1 mod 3) using the shot g = 9h/16, row (1,2,2), s in 0..5.
6912 M = 12288 R0 - 12393 h^2 + 11520 - 768 s r0^2 - 96 s^2 r0 h - 4 s^3 h^2 + 256 s  (formula_check.py).
For k >= 12 the right side mod 6912*64 = 2^14 * 27 depends only on (R0 mod 72, r0 mod 1728, k mod 18):
h^2 == 0 and 96 r0 h == 0 mod 2^14, and h mod 27 = 2^k mod 27 (period 18).  M is an integer iff 27 | RHS.
A class is covered if some s gives an integer M whose class mod 64 is Legendre-good for every member
(v2 <= 3 and the odd part decides 4^a(8b+7)); the size condition 0.057 <= M/g^2 <= 0.303 holds on the whole cell
(exact bounds in sizes9.py), so the box is automatic (M <= g^2) and only Legendre is needed."""
import sys
from collections import Counter
MOD=6912*64
def v2(x):
    k=0
    while x%2==0 and k<10: x//=2; k+=1
    return k
def legendre_good(c):        # c = M mod 64
    if c==0: return False
    v=v2(c)
    if v>3: return False
    if v%2==1: return True          # 4^a(8b+7) has even valuation
    return (c>>v)%8!=7
GOOD=[legendre_good(c) for c in range(64)]
res={}; firstfail={}
for kk in range(18):
    hm=pow(2,kk+18*2,27)            # h mod 27 for k == kk mod 18 (k >= 36 representative; period 18)
    cov=0; tot=0; fails=[]
    for R0 in range(6,72,8):
        for r0 in range(0,1728,2):
            # subcell: 2R0 == r0^2 + r0 h (mod 3)   (h mod 3 = 2^k mod 3)
            if (2*R0-r0*r0-r0*hm)%3: continue
            tot+=1; ok=False
            for s in range(6):
                # RHS mod 2^14*27, with h^2 and r0*h terms reduced via CRT (zero mod 2^14, known mod 27)
                odd=(12288*R0-12393*hm*hm+11520-768*s*r0*r0-96*s*s*r0*hm-4*s**3*hm*hm+256*s)%27
                if odd: continue
                two=(12288*R0+11520-768*s*r0*r0+256*s)%(2**14)
                # combine: RHS == two mod 2^14, == 0 mod 27  -> RHS mod 2^14*27 ; M = RHS/6912 mod 64
                rhs=next(x for x in range(two,2**14*27,2**14) if x%27==0)
                assert rhs%6912==0
                M=(rhs//6912)%64
                if GOOD[M]: ok=True; break
            if ok: cov+=1
            else: fails.append((R0,r0))
    res[kk]=(cov,tot); firstfail[kk]=fails[:3]
    print(f"k == {kk:2d} mod 18 (k mod 3 = {kk%3}): covered {cov}/{tot} subcell classes" + (f"; first uncovered (R0 mod 72, r0 mod 1728): {fails[:3]}" if fails else ""))
