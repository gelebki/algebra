# Agent A: identities and elementary constructions for sums of 7 tetrahedral numbers

Notation: Q(x) = (x^3 - x)/6. Code is in `/tmp/claude-0/-home-user-algebra/2a411d7f-d59b-567a-9c91-a4a3240d6102/scratchpad/A/`
(`ident.py`, `roots.py`, `cons.c`, `adv.py`).

**Bottom line.** I found no elementary, effective proof of "7 for all n > N0". For the natural families
("3 pairs + 1 free term", in all the variants below), I can show *why* it fails. In every variant,
the step that is still missing is one of:
(a) a divisor of n - Q(w) lying in a short window,
(b) a prime with a prescribed splitting type (a root mod p) in a short window, with conductor about n^2, or
(c) sums of three squares with bounded variables, which needs class numbers (Siegel; not effective).
None of these is available elementarily. Each is "almost all n" or GRH-strength. The numerical
evidence that the construction *works* is very strong (see section 3).

---

## 1. Verified identities (checked exactly with rational arithmetic, 2000 random cases each)

1. Pair: Q(u+x) + Q(u-x) = 2Q(u) + u x^2. This holds for half-integers u, x too.
2. Triple with x+y+z = 0: Q(u+x)+Q(u+y)+Q(u+z) = 3Q(u) + u(x^2+y^2+z^2)/2 + xyz/2.
   The cubic term xyz/2 does not go away. With z = 0 it reduces to a pair plus Q(u), so it gives nothing new.
3. Shift: Q(U+s) = Q(U) + Q(s) + U s (U+s)/2. So for odd U, Q(U+s) ≡ Q(s) (mod U),
   and Q(U-s) ≡ -Q(s) (mod U).
4. **Half-integer centres (useful).** For odd v and odd t_i:
   sum_{i=1..3} [Q((v+t_i)/2) + Q((v-t_i)/2)] = v((v^2-1)/8 + k), where t1^2+t2^2+t3^2 = 8k+3.
   By Gauss (every 8k+3 is a sum of three odd squares) **every k >= 0 works, with no exceptional set**.
   All arguments are >= 0 when every |t_i| <= v, which is guaranteed if 8k+3 <= v^2.
   The integer-centre version is: 6 terms = u^3 - u + u m, with m = x^2+y^2+z^2 and |x|,|y|,|z| <= u.
   This is guaranteed for every m <= u^2 except m of the form 4^a(8b+7).

## 2. Local structure of Q (computed in `roots.py`, `ident.py`, `adv.py`)

| modulus M | period of w -> Q(w) mod M | roots per period | worst gap between roots |
|---|---|---|---|
| 2^a | 2M | 1 or 5 | 2M |
| 3^b | 3M | exactly 3 (one in each class mod 3) | ≈ 3M |
| 2^a 3^b | 6M | 3 or 15 | up to ≈ 3.8M |
| any M with gcd(M,6)=1 | **M** | 0, 1, 3, ... (not surjective) | M |

- Q mod p (p >= 5) takes about 0.65p values. Q(w1)+Q(w2) is surjective mod every prime p <= 43
  (Cauchy-Davenport: 2·(2p/3) - 1 >= p). This is the 8-term mechanism (3 pairs + 2 free terms).
- **Stickelberger (verified, 0 violations in 3000 tests).** Let Δ_n = 4 - 972 n^2, the discriminant of
  t^3 - t - 6n. If (Δ_n/p) = -1, then Q(w) ≡ n (mod p) has *exactly one* root.
  This is the closest analogue of Watson's "cubing is a bijection mod p ≡ 2 (mod 3)".
  Here, though, the good primes depend on n.
- **Adversarial n exist.** For each finite set of small primes, a positive density of n has no root
  mod any of them. For all primes 5 <= p <= 29 the density is 1.7e-4, and the smallest such n is 1097.
  So any construction using moduli built from a *fixed* finite set of primes >= 5 fails on
  infinitely many n (an arithmetic progression's worth).

## 3. Main construction family and its exact status

**Construction A.** n = (u^3 - u) + u m + Q(w), with 0 <= m <= u^2 and m not of the form 4^a(8b+7).
This is 7 terms, all arguments >= 0, and the identity is rigorous.

**Construction B.** n = v((v^2-1)/8 + k) + Q(w), with v odd and 0 <= k <= (v^2-3)/8.
This is also 7 terms, and has no exceptional set.

**Verified by computation (`cons.c`):**
- A alone represents every n in (346197, 2·10^6]. Exactly 227 n <= 2·10^6 fail A, and the largest is 346197.
- B alone represents every n in (852847, 2·10^6]. Exactly 819 n <= 2·10^6 fail B.
- At n ≈ 10^12 (20 random samples), A has at least 1854 representations per n.
  Restricted to gcd(u,6)=1 and w < u, it still has at least 328.
  The count grows roughly like n^{1/3}.
- With u restricted to 2^a 3^b (the only surjective moduli), A **fails for 10 of 300 random n near 10^9**.
  At 10^12 the minimum count is 1. So the 2,3-adic-only version is not even true for all large n
  in practice.

**Lemma (rigorous, elementary).** Suppose gcd(u,6) = 1, and u^3 - u + Q(u-1) <= n <= 2u^3 - u
(roughly n/u^3 ∈ [7/6, 2]). Suppose also that n ∈ Q(Z/uZ), and that the resulting m is admissible.
Then n is a sum of 7 values of Q.
Proof: for gcd(u,6) = 1 the period of Q mod u is exactly u. So a root w lies in [0,u),
Q(w) < u^3/6, and the window fits.
So **7 for all n >= N0 reduces exactly to this:** for every n there is a u coprime to 6 with
u ∈ [(n/2)^{1/3}, (6n/7)^{1/3}] (a window of ratio 1.197) such that t^3 - t ≡ 6n has a root mod u
(plus control of the mod-8 exception, or Construction B with a more favourable size window).

### Why the reduction cannot be closed with the allowed tools (precise reasons)

1. **Surjective moduli 2^a 3^b: the window is too short.** The free term w must lie in an interval
   of length at most (6R u)^{1/3}, where R is the largest m we can certify. Elementarily R = u^2,
   which gives a window of 1.82u. Even the absolute limit R = 3u^2 gives only 2.62u.
   But a root is guaranteed only once per 2u (for u = 2^a), per 3u (for u = 3^b), or per 6u (mixed),
   and the worst gaps are attained. For u = 2^a we would need R >= (4/3)u^2.
   That fails rigorously: for example m = 4^k with u < 2^k <= 1.15u has only the representation (2^k,0,0).
   Certifying all other m would need r_3(m) lower bounds in spherical caps, which means class
   numbers (Siegel, not effective).
2. **Moduli coprime to 6: the window is fine, but a root is not guaranteed.** A root exists iff
   n ∈ Im(Q mod p) for every p | u. The guaranteed primes are those with (Δ_n/p) = -1, and there
   Δ_n has size about n^2 = X^6, with X = n^{1/3}. Finding such a prime in [X, 1.2X] needs a character
   sum over an interval of length X with conductor X^6. That is far below Pólya-Vinogradov (X^3)
   and even below Burgess (X^{1.5}). It needs GRH or effective Chebotarev for cubic fields of
   discriminant about n^2. Effective Chebotarev is not usable at this size.
3. **Averaging over u** (Σ_{u in window} ρ_n(u) > 0) is ideal counting in the cubic field
   Q[t]/(t^3 - t - 6n). The error term depends on the discriminant (about n^2) and swamps the
   main term. This is the same barrier as item 2.
4. **Different centres d·a_i with a regular form Σ a_i x_i^2** (for example (1,1,2), (1,1,3), ...).
   The modulus becomes d = gcd of the centres. But the bounded-variable constraint is set by the
   smallest coefficient, so the w-window stays at 1.82d against a period of 6d. There is no gain;
   the ratio window/period is the same as for equal centres.
5. **Unequal centres u, u, u+δ.** The extra δ z^2 gives modular freedom: Q(w) + δ z^2 is surjective
   mod p by Cauchy-Davenport. But the quotient then has to be x^2 + y^2 with z fixed, which is the
   sums-of-two-squares problem (needs a half-dimensional sieve, not elementary).
   **2 pairs + 3 free terms** has the same issue (a binary form).
6. **Free term near the centre** (w = αu ± β): by identity 3 this reduces to u | n ∓ Q(β),
   which is the same divisor-in-window problem.
7. **Six terms:** 3 pairs with no free term needs u | n with u ≈ n^{1/3}, which is plainly false
   (for example n prime). 2 pairs + 2 free terms gives a binary form. Nothing elementary is in sight.

## 4. Speculative / partial ideas (not proofs)

- In the coprime-to-6 regime, *any* prime factor p >= 5 of n, n-1, n-4, n-10, ... = n - Q(t)
  gives a simple root mod every power p^k. So u can be any product of such prime powers.
  A proof would need one such product in a 1.197-ratio window. That is a multiplicative-structure
  ("subset product") statement about prime factors of n - Q(t). It is plausible but not elementary.
- 2,3-adic flexibility combined with one prime p ∈ S_n: the period is then 6u, so it gains nothing.
  The factor 6 in the denominator is the real enemy, and it disappears only when gcd(u,6) = 1.

## 5. Ranked next steps

1. **Accept that this is non-elementary and make it effective another way.** The cleanest target is
   the Lemma in section 3. Look for an *explicit* (even if large) least-prime bound for primes p with
   (Δ_n/p) = -1 in [X, 1.2X], X ≈ n^{1/3}. Unconditionally this looks hopeless at n ≈ 10^21.
   Under GRH, explicit Bach-type bounds (about 2 log^2 of the conductor) make
   **"7 for all n" conditional on GRH** very plausible with a tiny N0. This is worth writing up as a
   GRH-conditional theorem.
2. Push the computational side: Construction A already works for every n in (346197, 2·10^6].
   A fast sieve version can certify A ∪ B up to much larger N, but it cannot replace a proof beyond 4.7e20.
3. Look at Watson's 8-term proof to confirm that it is "3 pairs + 2 free (Cauchy-Davenport)".
   Check whether its slack can absorb a *conditional* removal of one free term: when n ∈ Im(Q mod p)
   for the chosen prime, we get 7. This again needs good primes in a short window.
4. Lower priority: search for non-pair parametric identities with a quadratic remainder
   (the triple identity leaves xyz/2). I found none that removes the cubic term without
   collapsing to pairs.
