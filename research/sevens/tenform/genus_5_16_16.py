# Genus of <5,16,16> via passagemath (Sage) Genus; standard mass for rank 3 is 1/6 (patched: no symbolics).
from sage.all__sagemath_modules import *
from sage.quadratic_forms.genera.genus import Genus, GenusSymbol_global_ring
GenusSymbol_global_ring._standard_mass = lambda self: QQ(1)/6
from fractions import Fraction
import cypari2; pari=cypari2.Pari()
G=matrix(ZZ,3,3,[5,0,0,0,16,0,0,0,16])
g=Genus(G); print(g)
m=QQ(1)/6
for sym in g._local_symbols: m*=sym.mass()/sym._standard_mass()
print("mass (Conway-Sloane) =",m)
reps=g.representatives(); print("classes:",len(reps))
tot=Fraction(0)
for R in reps:
    au=int(pari(f"qfauto({[list(map(int,row)) for row in R.rows()]})".replace('], [','; ').replace('[[','[').replace(']]',']'))[0])
    tot+=Fraction(1,au)
    print(R.list(),"|O(L)| =",au)
print("sum 1/|O| =",tot," equals mass:",tot==Fraction(int(m.numerator()),int(m.denominator())))
# spinor genera
try:
    sg=g.spinor_generators(proper=True); print("spinor generators:",sg)
except Exception as e: print("spinor:",e)
