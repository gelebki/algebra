"""REPORT25 §1: geometric cutoff for 3-power scales on F (exact rationals).
For a template (a1,a2,a3) at scale g with r >= 0 and M >= 0:  n = Q(r) + C + gM >= C = (A g^3 - B g)/3,
A = sum a_j^3, B = sum a_j.  On F:  n <= nu_hi h^3 with nu_hi = nu* + 1e-5, and g = 3^a h/2^i.
So a shot can exist only if (A x^3 - B x/h^2)/3 <= nu_hi with x = 3^a/2^i; since B x/h^2 > 0 we use the
necessary condition A x^3 < 3 nu_hi + 3B x/h^2 <= 3 nu_hi + 1e-30 (h >= 2^44, x < 10).  Minimal A over rows: 3."""
from fractions import Fraction as Fr
from shots import ROWS
nus=Fr(2069062014389201055262519777682414630002857223679751566,2**180); nu_hi=nus+Fr(1,100000)
print(f"nu_hi = {float(nu_hi):.8f};  6Q(g) = g^3 - g <= C <= n < nu_hi h^3")
def possible(a,i,A,B,kmin=44):
    x=Fr(3**a,2**i); h2=Fr(2**(2*kmin))
    return A*x**3-B*x/h2 <= 3*nu_hi          # necessary (B x/h^2 is largest at the smallest h)
allowed={}
for a in range(0,10):
    for i in range(0,13):
        rows=[r['name'] for r in ROWS if possible(a,i,r['A'],r['B'])]
        if rows: allowed.setdefault(a,[]).append((i,len(rows)))
for a in sorted(allowed): print(f"a={a}: (i, #rows allowed) = {allowed[a]}")
print("a >= 8 impossible for i <= 12:", all(a<8 for a in allowed))
for a in (5,6,7): print(f"  a={a}: minimal i = {min(i for i,_ in allowed[a])}")
