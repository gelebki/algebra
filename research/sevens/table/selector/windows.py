"""REPORT25 §5: the binding constraint of the one-row selector is window/step.
Box window in Q: [n - (m^3+1) g^3, n - g^3] (row with all centres g, window m^3 g^2 for M).  For a row (1,1,1):
m = 1.  In r: width w ~ m^3 g^3 / (r^2/2) with r = Q^{-1}(n - ~1.5 g^3) ~ (6n)^{1/3}; integrality: three
progressions of step 6g (a >= 1).  Expected in-window roots per scale E = 3 w/(6g) = m^3 g^2/r^2.
Deterministic hit (every branch has a member) needs w >= 6g, i.e. m^3 >= 3 r^2/g^2.
Exact numbers (rational endpoints for r) over nu in [1,8) and gamma = g/h in [1/32, 2]."""
from fractions import Fraction as Fr
def rstar(nu,gam):
    T=nu-Fr(3,2)*gam**3
    if T<=0: return None
    return (6*float(T))**(1/3)
print(" gamma   E per scale (m=1) at nu=1, 1.35, 4, 7.9     m^3 needed for a sure hit (nu=1,1.35,4,7.9)")
for gam in (Fr(1,32),Fr(1,16),Fr(1,8),Fr(1,4),Fr(1,2),Fr(3,4),Fr(1),Fr(3,2),Fr(2)):
    Es=[]; need=[]
    for nu in (Fr(1),Fr(27,20),Fr(4),Fr(79,10)):
        r=rstar(nu,gam)
        if r is None or nu-2*gam**3<0 and nu-gam**3<0: Es.append('  -  '); need.append('  -  '); continue
        Es.append(f"{float(gam)**2/r**2:.4f}"); need.append(f"{3*r**2/float(gam)**2:8.1f}")
    print(f" {float(gam):6.4f}  "+"  ".join(Es)+"     "+"  ".join(need))
