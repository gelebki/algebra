"""Exact witness for the interior hole (nu,t)=(17/16,1/128), R0 = 6, r0 = 0 (mod 64).
For h = 2^k: r0 = h/64 (so t = 1/128 exactly), R0 = the integer == 6 mod 64 nearest h^2*17/16 - Q(r0)/h, n = Q(r0)+h R0.
Checks every shot of the table (i <= 3, all lifts j, all 20 rows) with the EXACT criterion on the actual M, then
explores deeper scales i <= imax as possible repairs.   Usage: python3 witness.py k [imax]"""
import sys
from fractions import Fraction as Fr
from rows import rows
Q=lambda x:(x**3-x)//6
k=int(sys.argv[1]); imax=int(sys.argv[2]) if len(sys.argv)>2 else 3
h=2**k; r0=h//64
base=Fr(17,16)*h*h-Fr(Q(r0),h)
R0=round(base); R0+= (6-R0)%64
if R0-base>32: R0-=64
n=Q(r0)+h*R0
def lift(n,h):
    e=h.bit_length()-1; u=0
    for i in range(e):
        if (Q(2*u)-n)%(1<<(i+1)): u+=1<<i
    return 2*u
assert lift(n,h)==r0 and (n-Q(r0))%h==0
print(f"k={k}: n = {n}\n  r0 = {r0} (= h/64), R0 = {R0} (== {R0%64} mod 64), n/h^3 = {float(Fr(n,h**3)):.12f}, t = {Fr(r0,2*h)}")
ROWS=rows(3)
best=None; wins=[]
for i in range(0,imax+1):
    hi=h>>i; ri=r0%(2*hi); j=0
    while True:
        r=ri+2*hi*j
        if Q(r)>n: break
        R=(n-Q(r))//hi
        for row in ROWS:
            M=R-(hi*hi*row['A']-row['B'])//3; cap=row['m']**3*hi*hi
            inside = 0<=M<=cap
            if inside:
                ok=row['P'](M)
                if ok: wins.append((i,j,row['t'],M))
                elif i<=3: print(f"  table shot i={i} j={j} row={row['t']}: M in range (M/h_i^2={float(Fr(M,hi*hi)):.4f}), M mod 64 = {M%64}: criterion FALSE")
            else:
                d=float(min(abs(Fr(M,hi*hi)),abs(Fr(M-cap,hi*hi))))
                if i<=3 and (best is None or d<best[0]): best=(d,i,j,row['t'],float(Fr(M,hi*hi)),row['m']**3)
        j+=1
print(f"  closest geometric near-miss among table shots: i={best[1]} j={best[2]} row={best[3]}: M/h_i^2 = {best[4]:.5f} vs window [0,{best[5]}] (distance {best[0]:.5f})")
tw=[w for w in wins if w[0]<=3]
print(f"  successful table shots (i<=3): {len(tw)}")
print(f"  successful shots at deeper scales 4..{imax}: {[w[:3] for w in wins if w[0]>3][:8]}")
