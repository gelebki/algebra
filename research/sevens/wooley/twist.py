# Exact checks for the twisted collision congruence  f(x) - f(y) = c  (mod p^k),  f(x) = x^3 - x.
import sympy as sp
x,y,c=sp.symbols('x y c')
F=x**3-x-y**3+y-c
# (1) no line components unless c = 0: substitute x = z*y + b with z^3 = 1 (lines through the points at infinity)
for z in [1, sp.Rational(-1,2)+sp.sqrt(3)*sp.I/2]:
    b=sp.symbols('b'); expr=sp.expand(F.subs(x, z*y+b))
    coeffs=sp.Poly(expr, y).all_coeffs()
    sol=sp.solve([sp.simplify(co) for co in coeffs], [b, c], dict=True)
    print('lines x = zeta*y + b, zeta =',z,': solutions (b,c) =',sol)
# (2) singular points of the affine curve
sol=sp.solve([sp.diff(F,x), sp.diff(F,y), F],[x,y,c],dict=True); print('singular points:',sol)
# (3) point counts mod p and p^2: diagonal share for c=0, and no diagonal points for c != 0
def count(pk, cc):
    vals={}
    for t in range(pk): vals.setdefault((t**3-t)%pk,[]).append(t)
    tot=0; diag=0
    for yv in range(pk):
        target=(yv**3-yv+cc)%pk
        for xv in vals.get(target,[]):
            tot+=1; diag+= (xv==yv)
    return tot,diag
for p in (5,7,11,13):
    for k in (1,2):
        pk=p**k
        t0,d0=count(pk,0); t1,d1=count(pk,p if k==2 else 1)
        print(f'p^{k}={pk}: c=0 total {t0}, diagonal {d0} ({d0/t0:.2f});  c={p if k==2 else 1}: total {t1}, diagonal {d1}')
