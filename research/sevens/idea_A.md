# Idea A: making the quadratic part universal with odd centres (triangular pairs)

The scripts are in `scratchpad/ideaA/` (a1–a9). Q(x) = (x^3 - x)/6. Everything below was checked numerically.

## 0. Unified setup (a1)
A pair Q(a) + Q(b) with sum v = a + b and difference d = a - b satisfies

    24(Q(a) + Q(b)) = v^3 - 4v + 3v d^2,   with d ≡ v (mod 2) and |d| <= v.

Write v = c·h. If c is odd and h is odd, the pair is a triangular pair and contributes c·h·T(x). If c is even, it is a square pair and contributes (c/2)·h·y^2.

A 7-term construction is 3 pairs plus one free term Q(w):

    n = Q(w) + cost(c, h) + h·m,   where m is represented by F_c (the form built from the three pieces).

Variables stay in range automatically when m <= W·h^2, with W = c_min^3/8.

## 1. Rigorous no-go facts for the odd-centre direction
**(a) Pairs vanish modulo g.** Suppose gcd(g, 6) = 1 and g | v. Then Q(a) + Q(v - a) ≡ 0 (mod g), because Q is odd and has period g mod g.

Hence, in any 3-pairs + 1 scheme, the prime-to-6 part g of the common factor must divide n - Q(w). Centres cannot absorb residues mod g, so idea (1) dies for every prime p >= 5.

With all pairs sharing an odd s, the scheme is exactly the criterion

    s | n - Q(w),   s^3 - s <= 8(n - Q(w)) <= 2s^3 - 4s,

which asks for a divisor of n - Q(w) in a window of multiplicative width 1.26 around N^{1/3}. In other words, it asks for ideals of norm about D^{1/6} in the cubic field defined by θ^3 - θ = 6n. That is a short-range ideal-counting problem, so it is neither elementary nor effective.

**(b) The common factor is forced to be 3^b.** Since the common factor h is odd and cannot contain primes >= 5, it must be h = 3^b. Scales are then a factor 27 apart, so the log-period has to be covered by the forms' windows.

**(c) Pure triangular / universal-T forms fail on size.** If any piece has c = 1 (as in T+T+T, T+T+5T, T+T+x^2, and so on), then W = 1/8. The w-window has length at most (6W)^{1/3}·h = 0.909h, which is shorter than the h needed below.

Exact worst-case computation (a6, mode cmin1, 27 such forms): **0% of the log-period is covered.** This is the precise reason the "universal quadratic part" idea fails. Universality removes the class step, but the odd centres force W = 1/8 < 1/6.

## 2. New positive lemma: the 3-adic digit trick (a1–a3, proved)
Let h = 3^b.

- **Centre digit.** The pair cost satisfies cost ≡ (Σc_i)·h/3 (mod h). So different forms shift the target by digit·h/3, where digit = Σc mod 3.
- **Lemma.** Inside any aligned block [jh, (j+1)h), the three preimages of a class mod h/3 carry exactly two distinct top digits, in the pattern (x, x, y).
  - *Proof:* f(w) = w^3 - w - 6T has unit derivative, so Hensel gives exactly one root mod 3^{b+1} in each class mod 3. Lagrange interpolation gives the root sum ≡ 0 (mod 3^{b+1}). A shift by h changes the digit by +1. Together these give Σx_i ≡ S (mod 3) with S ∈ {1, 2}, which excludes both the all-equal and the all-distinct patterns.
- **Consequences:**
  - two available digits give λ = 1 on aligned blocks;
  - three digits give λ = 1 on any block, and the first hit from 0 is 0.667h;
  - without the trick, λ = 2 from 0 and about 3 for arbitrary blocks.
- This also cleanly settles agent C's "3^b has λ ≈ 3" issue, provided forms with two digits are available at the same scale.

## 3. Forms catalogue (a5) and worst-case log-coverage (a6–a8)
I enumerated all 3-piece forms with c ∈ {1..11, 13, 15} (exceptions checked up to 4·10^5). The near-universal ones with c_min >= 2 include:

| form | in standard notation | largest exception seen |
|---|---|---|
| (2,3,4) | y^2 + 2z^2 + 3T | 23 only |
| (2,2,5) | y^2 + z^2 + 5T | 273 |
| (2,4,9) | y^2 + 2z^2 + 9T | 244 |
| (2,3,7) | — | 180 |
| (4,4,5) | — | 2748 |
| (9,10,11) | — | 78502 |
| … | 62 "finite-exception" forms in total | |

**Worst case over all residues of n mod h, h = 3^b:**

| forms used | log-period covered |
|---|---|
| all 35 forms with c_min >= 2 (b = 4, 5) | 0.94–0.955 |
| the same, without assuming exceptions are negligible (b = 5) | 0.92 |
| only forms with exceptions <= 1000 (7 forms) | **0** |

With all 35 forms, the gap is n/h^3 ∈ [1.09, 1.36]. In the restricted case the coverage drops to 0 because those forms nearly all have digit 0 and W = 1.

The coverage comes almost entirely from forms with W >= 8, such as (9,10,11), (7,8,10), (6,7,8) and (4,4,5). These are non-regular ternaries whose exception lists are only empirical. Proving them almost universal needs Duke–Schulze-Pillot, which is ineffective. Forms whose exceptions are 3-adic classes would need control of m mod 729, i.e. a w-range of about 243h; that is impossible.

**Sanity check (a9):** 327 explicit 7-term representations were built and verified, with all arguments >= 0.

## Verdict
The pure "universal quadratic part" idea is dead for two rigorous reasons:
- the prime-to-6 common factor must divide n - Q(w);
- W = 1/8 with λ >= 0.667 leaves 0% worst-case coverage.

The best salvage is the 3-adic digit lemma plus forms with c_min >= 2 at h = 3^b. It reaches about 94% worst-case log-coverage, but only by using forms whose almost-universality is not effectively provable, and a gap at n/h^3 ≈ 1.1–1.36 remains.

It could complement agent C's 2^a scheme for n ≢ 0 (mod 4), but on its own it does not plausibly yield a proof.
