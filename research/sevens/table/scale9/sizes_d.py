"""Exact size check (frozen REPORT17 cell, h >= 2^12) for odd scales g = d * 2^(k-i), d = 3,5,7,9, i = 2..5.
r = r0 + 2^(k-i+1) s (the dyadic lift), rho = r/g = (2^(i+1) t + 2 s)/d, nu_g = nu 8^i / d^3,
M/g^2 = nu_g - A/3 + B/(3g^2) - (rho^3 - rho/g^2)/6.  Rows: proved base rows (window 1) and (1,2,2) extended (window 3/2).
Also reports Q mod d: how many residues c have a solution of Q(r) == c (mod d) (period 6d)."""
from fractions import Fraction as Fr
nu0=Fr(17,16); dn=Fr(1,409600); t0=Fr(1,128); dt=Fr(1,1440000)
Q=lambda x:(x**3-x)//6
ROWS=[("(1,1,1)",3,3,1),("(1,1,2)",10,4,1),("(1,2,2)",17,5,1),("(1,2,2)ext",17,5,Fr(3,2)),("(1,1,4)",66,6,1),("(1,4,4)",129,9,1)]
for d in (3,5,7,9):
    img=len({Q(r)%d for r in range(6*d)})
    for i in range(2,6):
        gmin=Fr(d*2**(12-i)); tot=[]
        for name,A,B,W in ROWS:
            for s in range(0,400):
                lo_r=(2**(i+1)*(t0-dt)+2*s)/d; hi_r=(2**(i+1)*(t0+dt)+2*s)/d
                lo=(nu0-dn)*8**i/Fr(d**3)-Fr(A,3)-hi_r**3/6
                hi=(nu0+dn)*8**i/Fr(d**3)-Fr(A,3)+Fr(B,3)/gmin**2-lo_r**3/6+hi_r/(6*gmin**2)
                if lo>=0 and hi<=W: tot.append((name,s))
        nug=float(nu0*8**i/d**3)
        print(f"d={d} i={i}: nu_g={nug:8.3f}  size-valid shots: {len(tot):2d} {tot[:8]}{'...' if len(tot)>8 else ''}   [Q mod {d} hits {img}/{d} residues]")
