"""(1) Stop rule reachability: inside the frozen REPORT17 cell, at a fixed scale and fixed r0, vary R0 within its class
mod 8 (M122 moves by 16 per step) until -M122 is a nonsquare modulo every prime of a list.
(2) Exact witness for the first uncovered class of the scale-9 table (k == 0 mod 18, R0 == 6 mod 72, r0 == 0 mod 1728):
direct check that none of the nine shots at g = 9h/16 is integral, that the class is in the subcell, and that every
REPORT17 table shot (i<=3) fails."""
from fractions import Fraction as Fr
import sys
sys.path.insert(0,'..')
from rows import rows
Q=lambda x:(x**3-x)//6
def nonsq(a,p): a%=p; return a!=0 and pow(a,(p-1)//2,p)==p-1
def M122(n,h,r0):
    H=h//2; return (n-Q(r0+h))//H-(17*H*H-5)//3
def in_cell(n,h,r0): return abs(Fr(n,h**3)-Fr(17,16))<=Fr(1,409600) and abs(Fr(r0,2*h)-Fr(1,128))<=Fr(1,1440000)
# (1)
P=[3,5,7,11,13]; k=30; h=2**k; r0=h//64
base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base); R0+=(6-R0)%8
found=None
for step in range(0,100000):
    for sgn in (1,-1):
        R=R0+8*sgn*step; n=Q(r0)+h*R
        if not in_cell(n,h,r0): continue
        M=M122(n,h,r0)
        if all(nonsq(-M,p) for p in P): found=(n,R,M); break
    if found: break
n,R,M=found
print(f"(1) k={k}, r0=h/64: n = {n}\n    R0 = {R} (== {R%8} mod 8), M122 = {M}; -M122 nonsquare mod {P}: True; in cell: {in_cell(n,h,r0)}")
print(f"    hence no rational orthogonal map with denominator divisible by any of {P} takes ANY representation of M122 to an integral vector (stop_rule).")
# (2)
k=36; h=2**k; r0=h//64; r0-=r0%1728
base=Fr(17,16)*h*h-Fr(Q(r0),h); R0=round(base); R0+=(6-R0)%72
n=Q(r0)+h*R0
print(f"(2) k={k} (k mod 18 = {k%18}): r0 = {r0} (mod 1728 = {r0%1728}), R0 == {R0%72} mod 72, n = {n}, in cell: {in_cell(n,h,r0)}")
print(f"    subcell M122 mod 3 = {M122(n,h,r0)%3}")
g=9*h//16
for (name,A,B,s) in [("(1,2,2)",17,5,s) for s in range(6)]+[("(1,1,2)",10,4,10),("(1,1,2)",10,4,11),("(1,1,1)",3,3,13)]:
    C=(g**3*A-g*B)//3; r=r0+h//8*s; X=n-C-Q(r)
    print(f"    shot g=9h/16 {name} s={s:2d}: (n-C-Q(r)) mod g = {X%g}  -> {'integral' if X%g==0 else 'NOT integral (fails at the congruence)'}; size M/g^2 = {float(Fr(X,g**3)):.4f}")
wins=0
for i in range(4):
    hi=h>>i; ri=r0%(2*hi); j=0
    while True:
        r=ri+2*hi*j
        if Q(r)>n: break
        Rr=(n-Q(r))//hi
        for row in rows(3):
            Mx=Rr-(hi*hi*row['A']-row['B'])//3
            if 0<=Mx<=row['m']**3*hi*hi and row['P'](Mx): wins+=1
        j+=1
print(f"    REPORT17 table shots (i<=3) that succeed: {wins}")
