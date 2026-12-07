"""Exact size certificate for the scale g = 9h/16 shots on the frozen REPORT17 cell
|nu - 17/16| <= 1/409600, |t - 1/128| <= 1/1440000, h = 2^k >= 2^12:
   M/g^2 = nu*4096/729 - A/3 + B/(3 g^2) - (rho^3 - rho/g^2)/6,   rho = r/g = (32 t + 2 s)/9.
A row (A, B, window W, s) is size-valid if 0 <= M/g^2 <= W on the whole cell (rational interval arithmetic)."""
from fractions import Fraction as Fr
nu0=Fr(17,16); dn=Fr(1,409600); t0=Fr(1,128); dt=Fr(1,1440000); gmin=Fr(9*2**12,16)
def bounds(A,B,s):
    lo_r=(32*(t0-dt)+2*s)/9; hi_r=(32*(t0+dt)+2*s)/9
    lo=(nu0-dn)*Fr(4096,729)-Fr(A,3)-(hi_r**3)/6                       # corrections B/(3g^2) and rho/(6g^2) are >= 0
    hi=(nu0+dn)*Fr(4096,729)-Fr(A,3)+Fr(B,3)/gmin**2-(lo_r**3)/6+hi_r/(6*gmin**2)
    return lo,hi
ROWS=[("(1,2,2)",17,5,1),("(1,1,2)",10,4,1),("(1,1,1)",3,3,1)]
VALID={}
for name,A,B,W in ROWS:
    VALID[name]=[]
    for s in range(0,20):
        lo,hi=bounds(A,B,s)
        if lo>=0 and hi<=W: VALID[name].append(s); print(f"{name} s={s:2d}: M/g^2 in [{float(lo):.6f}, {float(hi):.6f}]  (window [0,{W}])")
print("size-valid s:",VALID)
