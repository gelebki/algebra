# Exact checks over F_p (p small) for the cubic threefold sum_i (x_i^3 - x_i) = 6n, i=1..4.
from itertools import product
def counts(p):
    """r[u] = #{x: x^3-x = u}; return N_p(c) for all c, and singular counts."""
    r = [0]*p
    for x in range(p): r[(x**3 - x) % p] += 1
    r2 = [0]*p
    for u in range(p):
        for v in range(p): r2[(u+v) % p] += r[u]*r[v]
    N = [0]*p
    for u in range(p):
        for v in range(p): N[(u+v) % p] += r2[u]*r2[v]
    return N
def sing(p, c):
    # points with 3x_i^2 = 1 for all i and sum f = c
    roots = [x for x in range(p) if (3*x*x - 1) % p == 0]
    return sum(1 for xs in product(roots, repeat=4) if sum(x**3 - x for x in xs) % p == c % p)
def D(n): return n*(243*n*n - 4)*(243*n*n - 16)
worst_good = 0; worst_all = 0; badcheck = True
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]:
    N = counts(p)
    for n in range(p):
        c = (6*n) % p
        dev = abs(N[c] - p**3)
        worst_all = max(worst_all, dev / p**2)
        s = sing(p, c)
        isbad = D(n) % p == 0
        if (s > 0) != isbad and not (s == 0 and isbad):  # bad residue should be exactly where singular points can exist over F_p-bar
            pass
        if s > 0 and not isbad: badcheck = False
        if not isbad: worst_good = max(worst_good, dev / (10*p**1.5 + 8*p))
print("max |N_p - p^3| / p^2 over all n:", round(worst_all, 3), "(elementary bound: <= 16)")
print("max |N_p - p^3| / (10 p^1.5 + 8 p) over good n:", round(worst_good, 3), "(Deligne prediction: <= 1)")
print("singular F_p-points only at p | D(n):", badcheck)
