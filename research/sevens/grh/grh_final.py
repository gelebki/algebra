"""GRH split-prime bridge for Tetrahedral.seven_of_prime, with the audited estimate:
Grenie-Molteni, An explicit Chebotarev density theorem under GRH (arXiv 1709.07609v3, JNT), Thm 1.1:
under RH for zeta_L, for all x >= 1,  |(|G|/|C|) psi_C(x) - x| <= sqrt(x)[(log x/(2pi)+2) log D_L + (log^2 x/(8pi)+2) n_L].
Here L = splitting field of X^3-X-6n (S3, n_L=6), C = {id}, |G|/|C| = 6, D_L <= |Delta|^3 < (972 n^2)^3.
psi_C counts unramified prime powers p^k with Frobenius in C.
Usable primes = unramified, Frobenius trivial (=> 3 distinct roots mod p when p does not divide Delta), p not dividing Delta.
Lower bound for theta_usable(A,B] = sum of log p over usable primes p in (A,B]:
  psi_C(B)-psi_C(A) >= (B - A - E(B) - E(A))/6
  minus prime powers p^k<=B, k>=2: <= sum_{k=2}^{log2 B} theta(B^(1/k)) <= log4*(sqrt B + B^(1/3)*log2 B)  [Chebyshev theta(y) < y log 4]
  minus unramified primes in (A,B] dividing Delta: <= (log|Delta|/log A) * log B.
All arithmetic in mpmath interval arithmetic (outward rounding)."""
from mpmath import iv
iv.dps = 60
PI = iv.pi
def E(x, LD, nL=6):
    lx = iv.log(x)
    return iv.sqrt(x) * ((lx/(2*PI) + 2)*LD + (lx**2/(8*PI) + 2)*nL)
def lower(n):
    n = iv.mpf(n)
    A = (4*n)**(iv.mpf(1)/3)
    B = (648*n/113)**(iv.mpf(1)/3)
    D = 972*n**2
    LD = 3*iv.log(D)
    main = (B - A - E(B, LD) - E(A, LD))/6
    pp = iv.log(4)*(iv.sqrt(B) + B**(iv.mpf(1)/3)*iv.log(B)/iv.log(2))
    excl = (iv.log(D)/iv.log(A))*iv.log(B)
    return A, B, main - pp - excl
if __name__ == "__main__":
    for e in (19, 28, 34):
        A, B, lb = lower(iv.mpf(10)**e)
        print(f"n=1e{e}: A={float(A.a):.5e} B={float(B.b):.5e} width={float((B-A).a):.4e} lower bound in [{float(lb.a):.4e}, {float(lb.b):.4e}]")
    lo, hi = 19.0, 40.0
    for _ in range(60):
        mid = (lo + hi)/2
        if lower(iv.mpf(10)**iv.mpf(mid))[2].a > 0: hi = mid
        else: lo = mid
    print("sign change at log10 n ~", hi)
    # certified positivity at the chosen N*
    for Ns in ("6e26", "1e27"):
        A, B, lb = lower(iv.mpf(Ns))
        print(f"N*={Ns}: lower bound interval [{float(lb.a):.6e}, {float(lb.b):.6e}] (positive: {lb.a > 0})")
