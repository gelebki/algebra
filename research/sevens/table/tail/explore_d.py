"""Exploration only (menu NOT enlarged): which odd scale factors d would give a working template shot at the
h = 2^60 miss?  Same rows, g = d 2^(k-i), exact integrality and exact criteria, standard box, i <= 12.
Also: geometric gaps of the GENUINE base shots (base rows at their own scale, integral singleton) for d = 1."""
import io, contextlib
from fractions import Fraction as Fr
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('tailmiss.py').read())
res={}
for d in range(1,100,2):
    G=family(d,12)
    ok=[x for x in G if x[6] and x[7]]
    res[d]=(sum(1 for x in G if x[6]),len(ok),ok[:2])
for d,(nb,nok,ex) in res.items():
    if nok: print(f"d={d:2d}: in-box shots {nb}, working {nok}, e.g. "+"; ".join(f"i={x[0]} {x[1]} s={x[2]} M/g^2={float(x[5]):.3f} M%8={x[4]%8}" for x in ex))
print("d without a working shot:",[d for d in res if res[d][1]==0])
