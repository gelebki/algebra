# Agent C: computational experiments on sums of tetrahedral numbers

Q(x) = (x^3 - x)/6. All scripts are in this scratchpad directory (`e*.py`, `c7lib.py`, `c7lib2.py`).
Because of the priority update, most of the effort went into constructions with 6 or 7 terms that could be provable.

## 0. A unified pair identity (used throughout)

For any a, b >= 0, put v = a+b and d = a-b. Then

    Q(a) + Q(b) = (v^3 - v)/24 + v (d^2 - 1)/8 .

- If v = 2u is even, then d = 2x and this is the usual 2Q(u) + u x^2.
- If v is odd, then d = 2x+1 and this is (v^3-v)/24 + v*T_x, with T_x = x(x+1)/2.

So any 6 terms are 3 such pairs, and any 7 terms are 3 pairs plus one free term. Mixing parities of v gives mixed square/triangular forms. Gauss's three-triangular theorem then gives "no excluded class", but only when v is odd.

## 1. Minimal number of terms up to 10^7 (e1_dp.py, about 20 s)

DP over multisets of positive tetrahedral numbers up to N = 10^7:

| min # terms | count of n <= 10^7 |
|---|---|
| 1 | 390 |
| 2 | 66,593 |
| 3 | 4,455,804 |
| 4 | 5,476,972 |
| 5 | **241** (largest **343867**); confirms the known list |
| >= 6 | 0 |

- **No n <= 10^7 needs more than 5 terms. The 241 numbers needing exactly 5 all lie below 343868.**
- The share of n needing 4 (that is, not a sum of 3) rises slowly: 0.47, 0.50, 0.53, 0.543, 0.548 in decades 10^3 through 10^7.
- The 241 exceptions are biased mod 5 and mod 10: their residues mod 5 are {0:0, 1:4, 2:116, 3:118, 4:3}, and mod 10 almost all are 2, 3, 7 or 8. This matches Q mod 5 taking only the values {0, 1, 4}.
- Robustness: let r_k(n) be the number of multisets of at most k terms. r5(n)/n^{2/3} has a minimum per decade of 0.032, 0.044, 0.047, 0.048 against a mean of about 0.106, so it is stable. r6(n)/n has a minimum of about 0.017 against a mean of 0.026. Even sums of at most 4 have min r4 = 2 on [10^6, 10^7].

## 2. Covering residues: how long must the free term's range be?

For a modulus M, let Lany(M) be the least L such that every interval of L consecutive w covers all of Z/M under Q (e2_cover.py, e9_sizecover.py).

- M = 2^a: Lany = 2M exactly. M = 3^b: Lany → 3M (2.99 at 3^5). Mixed 2^a 3^b is worse, between 2.7M and 5.8M. For M = 3·2^a the value cycles with period 3 in a through {2.67, 3.33, 4.67}.
- **Clean 2-adic dichotomy (e11_gaps.py, checked for a = 10, 12, 14):** for h = 2^a and target r,
  - if r ≡ 0 (mod 4), the solutions of Q(w) ≡ r (mod h) have maximal gap <= h, so λ <= 1;
  - if r ≢ 0 (mod 4), there is exactly one solution mod 2h, so λ = 2.

  With centres c_i h, the centre cost is ≡ 0 (mod h), so the target is n mod h. **The case therefore depends only on n mod 4.**
- For 3^b there is no clean class structure: the worst gap per class mod 27 lies in [2.67, 3.0]·h.

## 3. The 7-term construction (3 pairs + 1 free term) and its exact obstruction

    n = Σ_i [Q(c_i h + x_i) + Q(c_i h - x_i)] + Q(w) = cost(h,c) + h·m + Q(w),
    m = c1 x1^2 + c2 x2^2 + c3 x3^2,   cost = Σ (c_i^3 h^3 - c_i h)/3.

**Provable regime.** Require m <= c_min^3 h^2. Then any representation automatically has |x_i| <= c_i h. Also require the form to be regular, so that m is represented if and only if it avoids explicit local classes.

**Size identity.** Let W = c_min^3. The quadratic window then has width W h^3, and the free term must satisfy Q(w) ∈ [n - cost - W h^3, n - cost]. In units of h, the longest possible w-interval is (6W)^{1/3}. For c_min = 1 this is **1.817 h**, which is less than the λ = 2 needed for 2- and 3-powers.

This is the quantitative form of the "Q(w) too large" obstruction. In the limit, with u = n/h^3 - C and C = Σc^3/3, a whole residue system fits in the window if and only if

    u ∈ [λ^3/6, U(λ, W)],

with these values (e10_logcover.py):

| λ | W | feasible u |
|---|---|---|
| 2 | 1 | empty |
| 2 | 8 | [1.33, 8.92] |
| 2 | 27 | [1.33, 39.0] |
| 3 | 8 | [4.5, 8.04] |
| 1 (n ≡ 0 mod 4, h = 2^a) | 1 | [0.167, 1.115] |
| 1 | 8 | [0.167, 15.08] |

**Regular forms found.** I searched diagonal forms and checked their local rules against exact representation data up to 3·10^6 (e5_regsearch.py, e7b_tab.py). Seventeen forms have an exact key-based exception rule with no sporadic exceptions; I call this tier R:

    (1,1,1) (1,1,2) (1,1,3) (1,1,5) (1,1,6) (1,2,2) (1,2,3) (1,2,4) (1,2,5) (1,2,6)
    (1,3,3) (1,3,10) (1,5,10) (2,3,3) (2,5,6) (3,3,7) (3,7,7)

Tier R+ adds forms with only small sporadic exceptions (max 7541): (2,3,4), (1,1,10), (1,5,6), (2,2,5), (2,3,10), (1,2,9). Only (2,3,3), (2,5,6), (3,3,7) and (3,7,7) have c_min >= 2, which is what gives W >= 8.

**Deterministic size coverage.** I measured the fraction of the log-period of n for which some (h, form) has a full residue system inside the window. Where this holds, the congruence step is provable by size alone, and the only open part is m's class.

| family | form set | fraction of log-period covered |
|---|---|---|
| h = 2^a, n ≡ 0 (mod 4), λ = 1 | R | **0.796** |
| h = 2^a, n ≡ 0 (mod 4), λ = 1 | R+ | **0.918** |
| h = 2^a, n ≢ 0 (mod 4), λ = 2 | R | 0.36 |
| h = 2^a, n ≢ 0 (mod 4), λ = 2 | R+ | 0.54 |
| h ∈ {2^a, 3·8^k}, n ≢ 0 (mod 4) | R | 0.45 |
| h ∈ {2^a, 3·8^k}, n ≢ 0 (mod 4) | R+ | 0.63 |
| h = 3^b | R | 0.14 |
| h = 3^b | R+ | 0.19 |

The per-form t-intervals are listed in the outputs of e10_logcover.py and e12_mod4.py. The gaps are caused by too few regular forms with large c_min whose cost is close to c_min^3.

**Actual coverage**, meaning that some valid w exists, not only in the worst case (e6_c7.py, e13_split.py; random n, h up to n^{1/3}):

| variant | n ~ 1e8 | 1e15 | 1e25 | 1e40 |
|---|---|---|---|---|
| (1,1,1) only, h = 2^a (old lib) | 61% fail | | | |
| 13 R-forms with c_min = 1, h ∈ {2^a, 3^b} | 4.7% fail | 2.3% | 5.3% | 2.7% |
| 4 R-forms with c_min >= 2, h ∈ {2^a, 3^b} | 17% | 10% | 12% | 12% |
| all 17 R, h = 2^a only | 8.7% | 6% | 8.7% | 7.3% |
| all 17 R, h ∈ {2^a, 3^b} | 2% | 0.3% | 1% | 0.7% |
| **all 17 R, h any 3-smooth** | **0/300** | **0/300** | **0/300** | **0/300** |
| R+ (23 forms), h any 3-smooth | 0 | 0 | 0 | 0 |

The failure rates do not decay with n. For a fixed family the failing set has positive density, which is the expected behaviour of the scale-invariant obstruction.

**Split by n mod 4**, with h = 2^a only, n ~ 1e30 and 1500 samples:

- With the R forms, n ≡ 0 (mod 4) gives 0/383 failures, while each of the other classes fails about 11–12% of the time.
- With R+, the other classes fail about 3–4%.
- Restricted to n ≡ 0 (mod 4) and h = 2^a:
  - forms (1,1,1), (1,1,2), (1,2,2): 1.8% fail at 1e12, 0.8% at 1e30;
  - adding (1,1,3), (1,2,3), (1,2,4): 1.0% and 0.5%;
  - all of R: 0/600 at both sizes, and the last failure up to 2·10^5 is n = 172784.

**Robustness of the best variant** (all 3-smooth h with R; e8_robust.py, n ~ 1e20, 1500 samples): the number of distinct (h, form) pairs that succeed is at least **12**, with a median of 27.

**Exhaustive checks** of the best variant (e16_exh.py):

| range | failures | largest failure |
|---|---|---|
| [1, 1.5e5) | 88 | 98157 |
| [1.5e5, 4e5) | 35 | 356681 |
| [4e5, 7e5) | 15 | 681305 |
| [7e5, 1e6) | 8 | **995647** |
| [1e6, 1.15e6) | 0 | — |

The failures thin out (88, 35, 15, 8, 0 across these ranges), but small n have few admissible h, so the threshold is at least about 10^6.

300 constructed representations were checked explicitly (e17_check.py): 7 nonnegative tetrahedral numbers summing to n, with the form's x, y, z found by brute force.

**Why it is not yet a proof:** both steps rely on "many independent chances" rather than a guarantee.

- **Congruence step:** λ = 2 when n ≢ 0 (mod 4), and the regular forms with c_min >= 2 do not tile the log-scale. It is guaranteed only on the fractions in the table above.
- **Class step:** m must avoid the form's local exceptions, for example 4^k(8b+7). Controlling m mod 8 by the free term needs Q(w) mod 8h, which needs a w-range of 16h, so W >= 683 and c_min >= 9. No regular form has that.

  Some structure does exist. For n ≡ 0 (mod 4) and h = 2^a, consecutive solutions w0 and w0+h (both odd) give m-values that differ by (3w0^2 + 3w0 h + h^2 - 1)/6, which is odd. So the two candidates have opposite parity. This is a possible lever for a proof of the n ≡ 0 (mod 4) case.

## 4. Six terms: a short rigorous obstruction plus data

Three pairs with pair-sums v_i = c_i h and gcd(h, 6) = 1 give cost ≡ 0 (mod h), so **h | n** is necessary. For h = 2^a or 3^b the cost is a multiple of h/8 or h/3, so h/8 | n or h/3 | n. Any "common factor" 6-term construction therefore needs a divisor of n near n^{1/3}. This is impossible for primes.

Data (e18_six.py; all integers h, all R-forms, no free term):

- random n: success 33%, 35% and 32% at n ~ 1e6, 1e9 and 1e12;
- **primes near 10^6: 0 of 233 covered.**

Six terms therefore need ternary forms without a common factor, which puts the problem in Duke–Schulze-Pillot territory and makes it ineffective. Two pairs plus two free terms leaves a binary form, which is not elementary either.

## 5. Greedy subtraction (e15_greedy.py, n <= 10^7)

Subtracting one of the top K tetrahedral numbers below n leaves a remainder that is a sum of <= 3 terms with these frequencies:

| K | remainder is a sum of <= 3 |
|---|---|
| 1 | 4% |
| 5 | 11% |
| 10 | 17% |

Remainders that need 5 occur only while they are below 343867. Greedy only helps if the remainder lands in a provable family. The only provable positive-density families found are the 6- and 7-term constructions above, so greedy does not reduce the count.

## 6. Most promising lead

**7 terms = 3 pairs centred at c_i·2^a (a regular form c1 x^2 + c2 x2^2 + c3 x3^2) plus one free Q(w), starting with n ≡ 0 (mod 4).**

There the congruence step is clean: every interval of length h contains a solution, versus 1.817h available. Size coverage is 80–92% of the log-scale by worst-case analysis, and 100% empirically with 17 forms.

To make it a theorem one needs:

1. enough regular forms, or an extra degree of freedom, to make the feasible t-intervals tile a factor-8 log-period;
2. a parity/2-adic argument that among the >= 2 solutions in the window one gives m outside the exceptional classes;
3. a separate device for n ≢ 0 (mod 4), for example 3-power moduli, where λ ≈ 3 and the average gap is h, or forms with c_min >= 2.

Empirically, using all 3-smooth h with 17 regular forms, every n in [995648, 1.15·10^6] and every sampled n up to 10^40 has a 7-term representation of this provable type; at n ~ 10^20 each sampled n has at least 12 of them.
