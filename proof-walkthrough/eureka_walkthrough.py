#!/usr/bin/env python3
"""
Interactive walkthrough of Gauss's Eureka theorem:
    every natural number is a sum of three triangular numbers,
following Ankeny's proof exactly as formalised in lean/Proofs/ThreeSquares/.

Run:   python3 eureka_walkthrough.py            (menu)
       python3 eureka_walkthrough.py --n 2026   (walk through the proof for n = 2026)
       python3 eureka_walkthrough.py --check 3000   (run every step for n = 0..2999, no output)
Standard library only.
"""
import argparse
import math
import sys

# ---------------------------------------------------------------- presentation
USE_COLOR = sys.stdout.isatty()


def c(text, code):
    return f"\033[{code}m{text}\033[0m" if USE_COLOR else text


def head(t):
    print("\n" + c("━" * 72, "2"))
    print(c(t, "1;36"))
    print(c("━" * 72, "2"))


def ok(t):
    print(c("  ✔ ", "32") + t)


def say(t=""):
    print("  " + t if t else "")


PAUSE = True


def pause():
    if PAUSE:
        try:
            input(c("\n  [Enter] to continue … ", "2"))
        except EOFError:
            pass


# ---------------------------------------------------------------- number theory
def T(m):
    return m * (m + 1) // 2


def factorize(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def fmt_factors(f):
    if not f:
        return "1"
    return " · ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(f.items()))


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def jacobi(a, n):
    """Jacobi symbol (a | n) for odd n > 0."""
    assert n > 0 and n % 2 == 1
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def sqrt_mod(a, p):
    """A square root of a modulo the odd prime p (Tonelli–Shanks)."""
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1, "not a square"
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, cc, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        bb = pow(cc, 1 << (m - i - 1), p)
        m, cc, t, r = i, bb * bb % p, t * bb * bb % p, r * bb % p
    return r


def two_squares(N):
    for c_ in range(math.isqrt(N) + 1):
        d2 = N - c_ * c_
        d = math.isqrt(d2)
        if d * d == d2:
            return c_, d
    return None


def ceil_div(a, b):
    return -((-a) // b)


# ---------------------------------------------------------------- the proof, step by step
def squarefree_split(n):
    f = factorize(n)
    d, m = 1, 1
    for p, e in f.items():
        d *= p ** (e // 2)
        m *= p ** (e % 2)
    return d, m


def choose_q(m):
    c0 = (m - 1) // 2
    k = 4 * m
    q = c0 + k * ((m - c0) // k + 1)  # smallest number ≡ c0 (mod 4m) above m
    tried = []
    while not is_prime(q):
        tried.append(q)
        q += k
    return c0, q, tried


def find_lattice_point(m, q, b, h):
    """Search the box implied by F < 2m for an integer point with F = m."""
    best = None
    ymax = math.isqrt(4 * q) + 1
    Rmax = math.isqrt(2 * m) + 1
    for y in range(-ymax, ymax + 1):
        rem = 4 * q * m - m * y * y
        if rem <= 0:
            continue
        Amax = math.isqrt(rem) + 1
        for x in range(ceil_div(-Amax - b * y, 2 * q), (Amax - b * y) // (2 * q) + 1):
            base = 2 * q * x + b * y
            for z in range(ceil_div(-Rmax - base, m), (Rmax - base) // m + 1):
                if (x, y, z) == (0, 0, 0):
                    continue
                R = base + m * z
                F = R * R + 2 * q * x * x + 2 * b * x * y + 2 * h * y * y
                if F == m:
                    cand = (abs(x) + abs(y) + abs(z), x, y, z)
                    if best is None or cand < best:
                        best = cand
    assert best is not None, "Minkowski guarantees a point; search box too small?"
    return best[1:]


def run_proof(n, verbose=True):
    """Carry out every step for n; return (x, y, z) with T(x)+T(y)+T(z) = n."""
    out = say if verbose else (lambda *_: None)
    hd = head if verbose else (lambda *_: None)
    good = ok if verbose else (lambda *_: None)
    wait = pause if verbose else (lambda: None)

    # ---------- Step 1
    N83 = 8 * n + 3
    hd(f"STEP 1 · Reduce to three squares:   n = {n}   →   8n + 3 = {N83}")
    out("Identity: 8·T(m) + 1 = (2m+1)².  So if 8n+3 = a² + b² + c² with a, b, c odd,")
    out("then n = T((a−1)/2) + T((b−1)/2) + T((c−1)/2).")
    out("Squares mod 8 are 0, 1 or 4, and only 1+1+1 ≡ 3, so a, b, c are automatically odd.")
    out(f"Goal now: write {N83} as a sum of three squares.")
    wait()

    # ---------- Step 2
    d, m = squarefree_split(N83)
    hd(f"STEP 2 · Squarefree part:   {N83} = {d}² · {m}")
    out(f"Factorisation: {N83} = {fmt_factors(factorize(N83))}.")
    out(f"Pull out squares: d = {d}, m = {m} (squarefree: no prime appears twice).")
    assert d * d * m == N83 and all(e == 1 for e in factorize(m).values())
    out(f"d is odd, so d² ≡ 1 (mod 8) and m ≡ {N83} ≡ {m % 8} (mod 8).")
    assert m % 8 == 3
    good(f"m = {m} is squarefree and ≡ 3 (mod 8). If m = A²+B²+C², then {N83} = (dA)²+(dB)²+(dC)².")
    wait()

    # ---------- Step 3
    c0, q, tried = choose_q(m)
    hd(f"STEP 3 · The auxiliary prime q   (for m = {m})")
    out(f"c = (m−1)/2 = {c0}.  Check: c ≡ {c0 % 4} (mod 4) and 2c+1 = {2 * c0 + 1} = m.")
    out(f"Dirichlet: some prime q > m has q ≡ c (mod 4m = {4 * m}). Searching {c0} + {4 * m}k …")
    if tried:
        shown = ", ".join(str(t) for t in tried[:6]) + (" …" if len(tried) > 6 else "")
        out(f"  not prime: {shown}")
    good(f"q = {q} is prime.  q ≡ {q % 4} (mod 4),  2q+1 = {2 * q + 1} = {m} · {(2 * q + 1) // m}.")
    assert is_prime(q) and q % 4 == 1 and (2 * q + 1) % m == 0
    out()
    out("Now show −m is a square mod q, using Jacobi symbols:")
    j2, jm1, jqm = jacobi(2, m), jacobi(-1, m), jacobi(q, m)
    out(f"  (2 | m) = {j2:+d}   (m ≡ 3 mod 8)      (−1 | m) = {jm1:+d}   (m ≡ 3 mod 4)")
    out(f"  2q ≡ −1 (mod m), so (2|m)(q|m) = (−1|m), giving (q | m) = {jqm:+d}")
    jmq = jacobi(m, q)
    out(f"  q ≡ 1 (mod 4), so reciprocity gives (m | q) = (q | m) = {jmq:+d}")
    jneg = jacobi(-m, q)
    out(f"  (−m | q) = (−1 | q)(m | q) = {jacobi(-1, q):+d} · {jmq:+d} = {jneg:+d}")
    assert (j2, jm1, jqm, jmq, jneg) == (-1, -1, 1, 1, 1)
    r = sqrt_mod(-m, q)
    b = r if r % 2 == 1 else r + q
    h = (b * b + m) // (4 * q)
    good(f"b = {b}:  b² = {b * b} ≡ −m (mod q), b odd.   h = (b²+m)/(4q) = {h}")
    assert (b * b + m) % (4 * q) == 0
    wait()

    # ---------- Step 4
    hd("STEP 4 · Minkowski finds the lattice point")
    out(f"F(x,y,z) = R² + 2q·x² + 2b·xy + 2h·y²,  R = 2q·x + b·y + m·z")
    out(f"        = R² + {2 * q}x² + {2 * b}xy + {2 * h}y²,  R = {2 * q}x + {b}y + {m}z")
    out("Facts: F ≥ 0, F = 0 only at 0;  m divides F;  F = ‖Mv‖² with det M = m√m.")
    vol = 8 * math.sqrt(2) * math.pi / 3
    out(f"Ellipsoid F < 2m has volume (4π/3)(2m)^(3/2) / (m√m) = 8√2·π/3 ≈ {vol:.3f} > 8,")
    out("so it contains a nonzero integer point v.  Then 0 < F(v) < 2m and m | F(v), so F(v) = m.")
    x, y, z = find_lattice_point(m, q, b, h)
    R = 2 * q * x + b * y + m * z
    Nn = 2 * q * x * x + 2 * b * x * y + 2 * h * y * y
    A = 2 * q * x + b * y
    good(f"v = (x, y, z) = ({x}, {y}, {z}):  R = {R},  F = {R * R} + {Nn} = {R * R + Nn} = m")
    assert R * R + Nn == m and 2 * q * Nn == A * A + m * y * y
    out(f"So m = R² + N with N = {Nn}, and 2q·N = A² + m·y² with A = {A}:")
    out(f"   {2 * q} · {Nn} = {2 * q * Nn} = {A}² + {m}·{y}² = {A * A + m * y * y}")
    wait()

    # ---------- Step 5
    hd(f"STEP 5 · N = {Nn} is a sum of two squares")
    fN = factorize(Nn) if Nn > 0 else {}
    out(f"N = {fmt_factors(fN) if Nn else '0'}")
    bad = [p for p in fN if p % 4 == 3]
    if not fN:
        out("N has no prime factors at all.")
    for p, e in sorted(fN.items()):
        if p % 4 == 3:
            out(f"  p = {p} ≡ 3 (mod 4) appears {e} times (even, as the proof guarantees)")
            assert e % 2 == 0
        else:
            out(f"  p = {p} ≢ 3 (mod 4): no condition")
    if not bad:
        out("No prime ≡ 3 (mod 4) divides N, so the condition holds.")
    cc, dd = two_squares(Nn)
    good(f"N = {cc}² + {dd}²")
    wait()

    # ---------- assemble
    hd("CONCLUSION")
    a3 = sorted((abs(R) * d, cc * d, dd * d))
    out(f"m = {abs(R)}² + {cc}² + {dd}²  =  {m}")
    out(f"8n + 3 = {d}²·m = {a3[0]}² + {a3[1]}² + {a3[2]}²  =  {sum(t * t for t in a3)}")
    assert sum(t * t for t in a3) == N83 and all(t % 2 == 1 for t in a3)
    tx = [(t - 1) // 2 for t in a3]
    good(f"n = T({tx[0]}) + T({tx[1]}) + T({tx[2]}) = {T(tx[0])} + {T(tx[1])} + {T(tx[2])} = {n}")
    assert T(tx[0]) + T(tx[1]) + T(tx[2]) == n
    return tx


# ---------------------------------------------------------------- lessons on the building blocks
def lesson_triangular():
    head("Building block 1 · Triangular numbers and the identity 8·T(m) + 1 = (2m+1)²")
    say("T(m) = 1 + 2 + … + m = m(m+1)/2:  " + ", ".join(str(T(i)) for i in range(11)))
    say("Picture for m = 3: a square of side 2m+1 = 7 splits into 8 triangles of T(3) = 6 dots")
    say("(letters A–H) around one centre dot (*):")
    m = 3
    s = 2 * m + 1
    for i in range(s):
        row = []
        for j in range(s):
            dx, dy = j - m, i - m
            if dx == dy == 0:
                row.append(c("*", "1;31"))
                continue
            x, yy = dx, dy
            for qd in range(4):
                if -m <= yy <= -1 and -m <= x <= 0:
                    tri = 2 * qd + (0 if (x + m) <= (yy + m) else 1)
                    break
                x, yy = yy, -x
            row.append("ABCDEFGH"[tri])
        say("    " + " ".join(row))
    say("Each letter appears exactly T(3) = 6 times, so 49 = 8·6 + 1.")
    pause()


def lesson_mod8():
    head("Building block 2 · Squares modulo 8")
    say("a mod 8 :  " + "  ".join(str(a) for a in range(8)))
    say("a² mod 8:  " + "  ".join(str(a * a % 8) for a in range(8)))
    say("Only 0, 1, 4 occur, and 1 occurs exactly for odd a.")
    say("Three of them add to 3 (mod 8) only as 1 + 1 + 1: all three numbers are odd.")
    say("Same table shows why 8b + 7 is never a sum of three squares (no triple sums to 7).")
    pause()


def lesson_squarefree():
    head("Building block 3 · Squarefree part")
    say("Every n is uniquely d² · m with m squarefree (no prime twice). Examples:")
    for n in (12, 75, 99, 243, 1323, 2019):
        d, m = squarefree_split(n)
        say(f"  {n:5d} = {fmt_factors(factorize(n)):18s} = {d}² · {m}")
    pause()


def lesson_dirichlet():
    head("Building block 4 · Dirichlet's theorem on primes in progressions")
    say("If gcd(a, k) = 1, the progression a, a+k, a+2k, … contains infinitely many primes.")
    say("(Proved in 1837 with L-functions; Mathlib has it as Nat.forall_exists_prime_gt_and_eq_mod.)")
    for a, k in ((1, 4), (3, 4), (5, 12), (7, 20)):
        ps = [a + k * i for i in range(60) if is_prime(a + k * i)][:10]
        say(f"  a = {a:2d}, k = {k:2d}:  " + ", ".join(map(str, ps)) + ", …")
    say("If gcd(a, k) > 1 it fails: 2, 6, 10, 14, … are all even.")
    pause()


def lesson_quadratic():
    head("Building block 5 · Squares modulo a prime; Legendre and Jacobi symbols")
    p = 13
    sq = sorted({x * x % p for x in range(1, p)})
    say(f"Nonzero squares mod {p}: {sq}  (exactly half of 1..{p - 1})")
    say("Legendre symbol (a | p) = +1 if a is a nonzero square mod p, −1 if not, 0 if p | a.")
    say("  (a | 13) for a = 1..12:  " + " ".join(f"{jacobi(a, p):+d}" for a in range(1, p)))
    say("Jacobi symbol (a | n), n odd: multiply the Legendre symbols over the primes of n.")
    say("Rules used in the proof:")
    say("  (−1 | n) = +1 if n ≡ 1 (mod 4), −1 if n ≡ 3 (mod 4)")
    say("  ( 2 | n) = +1 if n ≡ ±1 (mod 8), −1 if n ≡ ±3 (mod 8)")
    say("  Reciprocity: (a | b) = (b | a) when a ≡ 1 (mod 4)   [else a sign (−1)^((a−1)(b−1)/4)]")
    say("Check reciprocity on primes:  p  q  (p|q) (q|p)  predicted sign")
    for p_, q_ in ((5, 7), (7, 11), (13, 17), (11, 19), (3, 29)):
        sign = -1 if (p_ % 4 == 3 and q_ % 4 == 3) else 1
        say(f"                            {p_:2d} {q_:2d}   {jacobi(p_, q_):+d}    {jacobi(q_, p_):+d}     {sign:+d}")
    say("For a prime p, (a | p) = +1 really means a square exists; we then find it (Tonelli–Shanks).")
    pause()


def lesson_minkowski():
    head("Building block 6 · Minkowski's convex body theorem")
    say("In ℝⁿ: a convex region symmetric about 0 with volume > 2ⁿ contains a nonzero integer point.")
    say("Why: shrink the region by ½. Its volume exceeds 1, so two copies of it translated by")
    say("different integer vectors overlap (pigeonhole on the unit cube). If ½u − ½w is an integer")
    say("vector with u, w in the region, it lies in the region by symmetry + convexity.")
    say("2-D picture: ellipse 3x² + 2xy + 2y² < 5 (area 5π/√5 ≈ 7.02 > 4). o = integer points inside:")
    for yy in range(3, -4, -1):
        row = []
        for x2 in range(-12, 13):
            x = x2 / 3
            inside = 3 * x * x + 2 * x * yy + 2 * yy * yy < 5
            if x2 % 3 == 0:
                xi = x2 // 3
                row.append(c("o", "1;32") if inside and (xi, yy) != (0, 0) else ("+" if (xi, yy) == (0, 0) else "·"))
            else:
                row.append(c("░", "36") if inside else " ")
        say("    " + "".join(row))
    say("In the proof (dimension 3): the ellipsoid F < 2m has volume 8√2π/3 ≈ 11.85 > 2³ = 8.")
    pause()


def lesson_two_squares():
    head("Building block 7 · Which numbers are sums of two squares?")
    say("Fermat/Euler: N = c² + d² ⇔ every prime p ≡ 3 (mod 4) divides N an even number of times.")
    for N in (13, 21, 45, 49, 63, 65, 98, 99, 117, 245):
        f = factorize(N)
        cond = all(e % 2 == 0 for p, e in f.items() if p % 4 == 3)
        rep = two_squares(N)
        say(f"  {N:4d} = {fmt_factors(f):14s} condition {'holds ' if cond else 'fails '}"
            f"→ {f'{rep[0]}² + {rep[1]}²' if rep else 'not a sum of two squares'}")
    say("Mathlib: Nat.eq_sq_add_sq_iff.  Step 5 checks exactly this condition for N.")
    pause()


LESSONS = [lesson_triangular, lesson_mod8, lesson_squarefree, lesson_dirichlet,
           lesson_quadratic, lesson_minkowski, lesson_two_squares]


def menu():
    while True:
        head("Gauss's Eureka theorem · interactive walkthrough")
        say("1–7  Building blocks: 1 triangular numbers  2 squares mod 8  3 squarefree part")
        say("                      4 Dirichlet  5 Legendre/Jacobi + reciprocity")
        say("                      6 Minkowski  7 sums of two squares")
        say("p    Walk through the whole proof for a number n of your choice")
        say("a    All building blocks in order, then the proof for n = 2026")
        say("q    Quit")
        try:
            ch = input(c("\n  choice: ", "1")).strip().lower()
        except EOFError:
            return
        if ch == "q":
            return
        if ch.isdigit() and 1 <= int(ch) <= 7:
            LESSONS[int(ch) - 1]()
        elif ch == "p":
            try:
                n = int(input("  n = ").strip())
                assert n >= 0
            except (ValueError, AssertionError, EOFError):
                say("Please enter a natural number.")
                continue
            run_proof(n)
        elif ch == "a":
            for les in LESSONS:
                les()
            run_proof(2026)


def main():
    global PAUSE
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--n", type=int, help="walk through the proof for this n")
    ap.add_argument("--no-pause", action="store_true", help="do not wait for Enter")
    ap.add_argument("--check", type=int, metavar="K", help="run every step silently for n = 0..K-1")
    args = ap.parse_args()
    if args.no_pause:
        PAUSE = False
    if args.check:
        for n in range(args.check):
            run_proof(n, verbose=False)
        print(f"All steps checked for n = 0 … {args.check - 1}.")
    elif args.n is not None:
        run_proof(args.n)
    else:
        menu()


if __name__ == "__main__":
    main()
