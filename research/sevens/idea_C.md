# Idea C — algebraic identities for 7 tetrahedral numbers

Q(x) = (x^3 - x)/6 = C(x+1,3).  Scripts are in `scratchpad/ideaC/`. Every identity below was checked
exactly with a small multivariate polynomial class (`poly.py`, `identities.py`, all True).

## 0. Summary

* **Mechanism found: "half-pairs + Vieta".** Three pairs with a half-integer centre turn the
  quadratic part into a sum of three **triangular** numbers. Gauss's Eureka theorem has no
  local obstruction, and in the range used below **every** representation automatically
  satisfies the size bounds. So a 7-term representation needs only one thing: an odd v such that
  v | n - Q(z), with n - Q(z) in a window of relative width 2 around v^3/8.
  The free term's size, which is the usual killer, is controlled by a new algebraic remark.
  x^3 - x - 6n has **no x^2 term**. So if it splits completely mod v, its three roots sum to 0 mod v,
  and the least root satisfies r <= 2v/3. Then Q(r) <= (4/81) v^3 < v^3/8, and the window survives.
* **Theorem A (elementary, proved below):** if gcd(v,6)=1, x^3 - x - 6n splits into linear factors mod v, and
  (v^3-v)/8 + Q(floor(2v/3)) <= n <= v(v+1)^2/4, then n is a sum of 7 tetrahedral numbers, with
  an explicit construction. The window in v has ratio about 1.1276.
* **Consequence under GRH:** a completely split prime p exists in [(4n)^{1/3}, 1.1276 (4n)^{1/3}]
  for all large n. This follows from effective Chebotarev with an S3 closure, |C|/|G| = 1/6, and d_L << n^6.
  So under GRH every large n is a sum of <= 7 tetrahedral numbers. A rough Oesterle-type
  constant gives "large" ≈ 1e28 (see `grh_estimate.py`). That is not < 1e20, and the estimate is
  order-of-magnitude only.
* **Unconditionally this does NOT give a proof.** It needs a completely split prime (or split
  modulus) of size ≈ d_K^{1/6} in a short window. Unconditional least-split-prime bounds are
  d^{C} with large C. For every finite set of small primes there are infinitely many n with no
  split prime in the set (CRT), so no fixed "small" modulus works. I found no elementary
  substitute. This is the same wall as "artificial bijectivity" (see §3), just moved from a residue
  problem to a prime-ideal-in-short-interval problem.
* **Numerics:**
  - The weaker "Scheme H" (same identity, any root, no Vieta) represents **every n in (852847, 1e9]**
    (1e8–1e9 checked in segments by `schemeH_seg.py`, 0 uncovered). The minimum number of representations per dyadic block grows: 11 at 3e7–6e7.
  - Theorem A's split-prime construction gives verified explicit 7-term representations at
    n ~ 1e9 to 3.5e20. About 16.6% of the window primes split completely: about 12,000 of about 72,000 at 1e20.

## 1. Identities (all verified exactly)

1. Pair: Q(u+x) + Q(u-x) = 2Q(u) + u x^2.
2. Half-pair (centre m+1/2): Q(m+1+y) + Q(m-y) = 2Q(m+1/2) + (2m+1)T(y) + (2m+1)/8.
3. **Three half-pairs**, with v = 2m+1:
   sum_{i=1}^3 [Q(m+1+y_i) + Q(m-y_i)] = (v^3 - v)/8 + v (T(y_1)+T(y_2)+T(y_3)).
   The terms are >= 0 iff y_i <= m+1, because Q(-1) = Q(0) = 0.
4. Triple: Q(u+a)+Q(u+b)+Q(u-a-b) = 3Q(u) + u(a^2+ab+b^2) - ab(a+b)/2.
   With b fixed, this is just a pair with centre u - b/2 plus Q(u+b), so there is nothing new.
5. **Four-block:** with shifts ((p+q+r)/2, (p-q-r)/2, (q-p-r)/2, (r-p-q)/2),
   sum Q(u+e_i) = 4Q(u) + (u/2)(p^2+q^2+r^2) + pqr/2. It uses a^3+b^3+c^3+d^3 = 3(a+b)(a+c)(a+d) when a+b+c+d = 0.
   Four terms give a ternary sum of squares, but the cubic pqr/2 has the same order as the main
   term (u^3) and couples to the residue. It is just a recoordinatisation of four arbitrary terms, so it is a dead end.
6. General k-block: sum Q(u+a_i) = kQ(u) + u^2 S1/2 + u S2/2 + sum Q(a_i), with signed a_i.
   Watson's trick is the choice of a block with sum Q(a_i) = 0.
7. Q(x) - Q(y) = (x-y)(x^2+xy+y^2-1)/6. Q(2t+1) = 4 * (square pyramidal number)(t).
   Q(tu+r) ≡ Q(r) mod u when gcd(u,6) = 1.

## 2. Scheme H and Theorem A

**Lemma (safe range).** If 0 <= K <= T(m+1), then K = T(y1)+T(y2)+T(y3) with all y_i <= m+1.
*Proof.* By Gauss's Eureka theorem, 8K+3 = sum of three odd squares (2y_i+1)^2. Each square is <= 8K+3 <= 8T(m+1)+3 < (2m+3)^2 + 1.
So 2y_i + 1 <= 2m+3. ∎ No bounded-representation lemma is needed.

So for odd v = 2m+1: if v | N := n - Q(z) and (v^3-v)/8 <= N <= (v^3-v)/8 + v T(m+1) = v(v+1)^2/4,
then n = Q(z) + six half-pair terms is a sum of 7 values of Q at arguments >= -1 (and Q(-1) = 0).
This is **Scheme H**. No 2-adic or 3-adic obstruction remains. The only condition is the divisor/residue
condition n ≡ Q(z) (mod v) together with the size of Q(z).

**Vieta lemma.** Suppose x^3 - x - c ≡ (x-r1)(x-r2)(x-r3) mod v. Then r1+r2+r3 ≡ 0 mod v, since the x^2 coefficient is 0.
With least residues the sum is v or 2v, unless all three are 0, which is impossible. Hence min r_i <= 2v/3.
For composite squarefree v, or prime powers by Hensel when p does not divide the discriminant, the roots
can be chosen via CRT so that they are "distinct at every prime", and the factorisation holds mod v.
Checked by brute force for all v < 465: max(min root/v) = 0.6499.

**Theorem A.** Let gcd(v,6) = 1, let x^3 - x - 6n split into linear factors mod v, and let
(v^3-v)/8 + Q(⌊2v/3⌋) <= n <= v(v+1)^2/4. Take the least root r <= 2v/3. Then v | n - Q(r), because 6 is
invertible mod v. Also K = (n - Q(r) - (v^3-v)/8)/v is in [0, T(m+1)]. So n is a sum of 7 tetrahedral
numbers. ∎ The window is v ∈ [(4n)^{1/3}, (n/0.17438)^{1/3}], a ratio of 1.1276.

`vieta_large.py` and `vieta_1e20.py` build this explicitly: they find the roots by Cantor–Zassenhaus, write K as a sum of three triangular numbers via Cornacchia, and assert the sum equals n. Example at n = 191272006016166179896:
p = 9730367, x = [323753, 8820339, 4868629, 4868114, 910028, 4861738, 4862253].

**Why Theorem A cannot be closed elementarily.** "x^3 - x - 6n splits mod p" means that p splits completely in
the cubic field K_n = Q(θ), θ^3 - θ = 6n, whose discriminant is about 972 n^2. We need such a p of size about d^{1/6} in a
window [X, 1.13X]. Under GRH this holds; the main term ~ X/(6 log X) beats √X log d. Unconditionally, the best results on the least split prime
are polynomial in d with large exponents, and Siegel zeros intervene. Composite v does not help: for any finite
set S of primes, the set of n for which no p ∈ S splits has positive density (CRT). The elementary handle
"p | f(k) for some small k" only rewrites the problem as "n - Q(k) has a divisor in a short window". That is an Erdős–Ford-type
question for one fixed n, and it is not provable by current methods.

**Numerics** (`schemeH_cover.py`, `schemeH_count.py`, `vieta_cover.py`):
* Scheme H with z ≥ 0 arbitrary covers all n ≤ 1e9 except 502 values, the largest being **852847**
  (segmented run [1e8,1e9]: 0 uncovered).
  Minimum number of representations per dyadic block:
  2 (1e6–2e6), 3, 2, 6, 10, 11 (3.3e7–6.6e7). The mean grows like n^{1/3}: 24.5 → 77.0.
* Theorem A alone (split v only) is much sparser at small n: it misses 12% of n in [4e6, 8e6]. This is expected, since there are only
  about 30·(1/6) candidate v. At 1e20 there are about 12,000 split primes in the window.

## 3. Directions that are dead ends, and why

* **Artificial bijectivity (2).** For any polynomial g, the image of Q∘g mod p is contained in the image of Q mod p. That image has size about 2p/3:
  measured 3/5, 5/7, 7/11, ..., 39/59. x^3 - x is the Dickson polynomial D_3(x, 1/3), and it is never a permutation of F_p for p ≥ 5.
  So no substitution yields bijectivity mod p, nor mod any v that has a prime factor ≥ 5.
* **2-3-smooth moduli.** Q is onto mod 2^a 3^b, but the least window Z with Q([0,Z)) = Z/M is up to about 5.6M
  (`residues.py`; e.g. M=5832 gives Z/M = 5.60). Then Q(z) can be about 30 M^3, far above the block size of about M^3.
  In the half-integer version, v = 3^b needs z mod 3v (3 Hensel-unique roots), and powers of 3 are too sparse for the 1.26 window.
  This confirms it is dead.
* **Triples / four-blocks / mixed centres (3).** Every variable used to control the residue mod the centre becomes
  O(1)-determined, so it drops out of the quadratic form. With 7 terms you need 6 terms for a ternary form and 1 for the residue.
  A ternary form from 4 terms (the four-block) carries the cubic pqr/2 of full size. Mixed centres
  give non-diagonal ternary forms with spinor or ineffective issues. The only gain available is in the choice of the modulus, which is how Theorem A works.
* **Transfers (4).** The equation Q(a)+Q(b) = Q(c) has only 56 solutions with c ≤ 3000: (4,4,5), (9,15,16), (21,55,56), .... This set is too thin to impose on
  a representation.
* **Watson's 8 (not consulted; reconstruction).** Q(z1)+Q(z2) is onto mod every p ≥ 5 (checked to 59). This follows from Cauchy–Davenport,
  since |Im Q| > p/2. The curve Q(z1)+Q(z2) ≡ t has about p points, so the two free terms can be taken small (Weil/Bertrand).
  With 3 pairs that gives 8 terms. Saving the 8th term means replacing "about p points on a curve" with "≤ 3 roots".
  The Vieta lemma does this deterministically, but only for completely split moduli. Their existence in a short window is
  exactly the GRH/Chebotarev input.

## 4. Verdict
The best structural mechanism is the combination of the half-integer three-pair block (Gauss Eureka, no local obstruction,
automatic size bounds) with the Vieta root bound (trace-zero cubic, root ≤ 2v/3). It reduces "7 for n large" to a clean
statement: a prime that splits completely in Q(θ), θ^3 - θ = 6n, lies in [(4n)^{1/3}, 1.1276 (4n)^{1/3}].
* This gives a **GRH-conditional** proof for large n (rough threshold 1e28; I have not checked whether this is in the literature).
* It strongly supports the conjecture that Scheme H works for all n > 852847.
* It does **not** give an unconditional elementary proof. The missing step is a short-interval least-split-prime
  statement, at the level of d^{1/6}, which is beyond current unconditional technology.
