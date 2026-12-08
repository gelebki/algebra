"""Exact residue certificate for the REPORT18/19 subcell (R0 == 6 mod 8, 2R0 == r0^2 + r0 h mod 3) using
(A) row (3,4,4) at g = h/4, j = 1, 2:  3 M_j = 12 R0 - 155 g^2 + 11 - j(3 r0^2 + 6 r0 g j + 4 g^2 j^2 - 1);
(B) REPORT19's nine g = 9h/16 shots (table9.evaluate).
Periodicity (k >= 12):  M_j mod 4 depends on (g mod 12, r0 mod 12);  M_j mod 9 on (R0 mod 9, r0 mod 27, g mod 27),
g = 2^(k-2) mod 27 has period 18 in k;  table9 depends on (R0 mod 72, r0 mod 1728, k mod 18).
Classes: R0 mod 72 (== 6 mod 8), even r0 mod 1728, k mod 18.  (3,4,4) passes on a class when M_j == 0,3 mod 4 and
M_j mod 9 in {1,2,3,4,5,7,8} (sufficient: then M_j != 9^s(9t+6)); M_j == 6 mod 9 is a definite failure;
M_j == 0 mod 9 is left to the exact valuation analysis (exact344.py)."""
import sys
from collections import Counter
from table9 import evaluate
def m344(R0,r0,gm,j,mod):        # M_j mod `mod`, computing 3M_j mod 3*mod with g given mod 3*mod
    num=(12*R0-155*gm*gm+11-j*(3*r0*r0+6*r0*gm*j+4*gm*gm*j*j-1))%(3*mod)
    assert num%3==0; return (num//3)%mod
summary={}
residual={}
for kk in range(18):
    k=kk+36; g27=pow(2,k-2,27); g12=pow(2,k-2,12); hm3=pow(2,k,3)
    C=Counter(); res=[]
    for R0 in range(6,72,8):
        for r0 in range(0,1728,2):
            if (2*R0-r0*r0-r0*hm3)%3: continue
            mod4=[m344(R0%12*0+R0,r0%12,g12,j,4) for j in (1,2)]
            assert mod4==[0,3], (kk,R0,r0,mod4)
            m9=[m344(R0%9,r0%27,g27,j,9) for j in (1,2)]
            ok344=any(x not in (0,6) for x in m9)
            if ok344: C['(3,4,4) certified']+=1; continue
            ev=evaluate(kk,R0,r0)
            if any(e[0]=='ok' for e in ev): C['certified by g=9h/16']+=1; continue
            C['uncertified']+=1; res.append((R0,r0,tuple(m9)))
    summary[kk]=dict(C); residual[kk]=res
    print(f"k == {kk:2d} mod 18 (k mod 3 = {kk%3}): {dict(C)}" + (f"  e.g. (R0 mod 72, r0 mod 1728, (M1,M2) mod 9) = {res[:3]}" if res else ""))
import pickle; pickle.dump(residual,open("residual344.pkl","wb"))
