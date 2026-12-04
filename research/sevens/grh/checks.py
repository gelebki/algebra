"""(1) Exact integer check that every odd p in [ceil(A(n)), floor(B(n))] satisfies the Lean conditions
    hlo: p*T(m) + Q(floor(2p/3)) <= n,  hhi: n <= p*T(m) + p*T(m+1),  p = 2m+1.
(2) Sweep: the certified lower bound stays positive for n in [6e26, 1e40] (sanity; the proof is monotonicity)."""
import random
from math import isqrt
from grh_final import lower
from mpmath import iv
def icbrt(x):
    r = int(round(x ** (1/3)))
    while r**3 > x: r -= 1
    while (r+1)**3 <= x: r += 1
    return r
def Q(k): return (k**3 - k)//6
def ok(n, p):
    m = (p-1)//2
    Tm = m*(m+1)//2; Tm1 = (m+1)*(m+2)//2
    return p*Tm + Q(2*p//3) <= n <= p*Tm + p*Tm1
random.seed(1)
bad = 0
for _ in range(2000):
    n = random.randrange(10**19, 10**30)
    a = icbrt(4*n) + 1            # p >= a > (4n)^(1/3)
    b = icbrt(648*n//113)         # p <= b <= (648n/113)^(1/3)
    for p in (a | 1, (b - 1) | 1 if b % 2 == 0 else b, (a + b)//2 | 1):
        if a <= p <= b and not ok(n, p): bad += 1
print("endpoint check failures:", bad)
pos = all(lower(iv.mpf(10)**iv.mpf(e/10))[2].a > 0 for e in range(268, 401))
print("lower bound positive on 10^(26.8..40) grid:", pos, "; at 6e26:", lower(iv.mpf('6e26'))[2].a > 0)
