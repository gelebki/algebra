"""Feasibility of the GRH split-prime bridge for Tetrahedral.seven_of_prime.
Interval arithmetic (mpmath.iv). Error term E(x) is a PARAMETER: provisional Grenie-Molteni form,
to be replaced by the audited statement."""
from mpmath import iv, mpf
iv.dps = 50
PI = iv.pi
def E_GM(x, LD, nL=6):
    lx = iv.log(x)
    return iv.sqrt(x) * ((lx/(2*PI) + 2)*LD + (lx**2/(8*PI) + 2)*nL)
def bounds(n):
    n = iv.mpf(n)
    A = (4*n)**(iv.mpf(1)/3)            # p >= A  => upper Lean condition
    B = (648*n/113)**(iv.mpf(1)/3)      # p <= B  => lower Lean condition
    return A, B
def lower(n, E=E_GM):
    A, B = bounds(n)
    n = iv.mpf(n)
    D = 972*n**2                         # |Delta| < 972 n^2
    LD = 3*iv.log(D)                     # log d_L <= 3 log|Delta|
    r = iv.log(D)/iv.log(A)              # #primes > A dividing Delta
    higher = iv.mpf('15.06')*iv.sqrt(B)     # 6 pi(sqrt B) log B, Rosser-Schoenfeld pi(y) <= 1.25506 y/log y
    lb = (B - A) - E(B, LD) - E(A, LD) - higher - 12*r*iv.log(B)
    return A, B, lb
if __name__ == "__main__":
    for e in (19, 28, 34):
        A, B, lb = lower(iv.mpf(10)**e)
        print(f"n=1e{e}: A={float(A.a):.4e} B={float(B.b):.4e} width={float((B-A).a):.4e} lower={float(lb.a):.4e}..{float(lb.b):.4e}")
    # bisection on log10 n for sign change
    lo, hi = 19.0, 40.0
    for _ in range(60):
        mid = (lo+hi)/2
        if lower(iv.mpf(10)**iv.mpf(mid))[2].a > 0: hi = mid
        else: lo = mid
    print("sign change near log10 n =", hi)
