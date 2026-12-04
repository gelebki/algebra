from fractions import Fraction
def Q(x): return (x**3 - x)//6
def density(p, j, n):
    """#{x in Z/(6 p^j)^4 : sum Q(x_i) = n mod p^j} * p^j / (6p^j)^4  (Q mod p^j has period 6 p^j)."""
    M = 6 * p**j; m = p**j
    r = [0]*m
    for x in range(M): r[Q(x) % m] += 1
    r2 = [0]*m
    for u in range(m):
        if r[u]:
            for v in range(m): r2[(u+v) % m] += r[u]*r[v]
    tot = sum(r2[u]*r2[(n-u) % m] for u in range(m))
    return Fraction(tot * m, M**4)
for p, js in ((2, range(1, 6)), (3, range(1, 5))):
    for n in range(p**3):
        vals = [density(p, j, n) for j in js]
        if n < 4 or p == 2: print(p, n, [float(v) for v in vals])
    # min over n of the stable value
mins = {}
for p, j in ((2, 4), (3, 3)):
    mins[p] = min(density(p, j, n) for n in range(p**(j+1)))
print("min sigma_2 (j=4):", float(mins[2]), " min sigma_3 (j=3):", float(mins[3]))
# Hensel at good primes: density(p,2,n) == density(p,1,n) when p does not divide D(n)
def D(n): return n*(243*n*n - 4)*(243*n*n - 16)
ok = True
for p in (5, 7):
    for n in range(p*p):
        if D(n) % p and density(p, 2, n) != density(p, 1, n): ok = False
print("sigma(p^2) == sigma(p) at good p=5,7:", ok)
