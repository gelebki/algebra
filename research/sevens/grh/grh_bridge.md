# GRH split-prime bridge for `Tetrahedral.seven_of_prime`: feasibility result

## Verdict

**The bridge works.**

Assume GRH (RH for ζ_L, where L is the splitting field of f_n = X³ − X − 6n). Then the published Grenié–Molteni explicit Chebotarev theorem gives, for every n ≥ N* = 6·10²⁶, a prime p in the exact window of `seven_of_prime` at which f_n has three distinct roots.

The finite side needs four-term coverage of [343868, B_min] with B_min = 248,019,763. Three exact interval extensions then reach 6.0003·10²⁶ ≥ N*, while B_min − 1 reaches only 5.9985·10²⁶. Our exact C computation covers [343868, 3·10⁸].

So: **under GRH, every n is a sum of at most 7 tetrahedral numbers.** Status of the pieces:

| Piece | Status |
|---|---|
| Window criterion `seven_of_prime` | Lean-certified |
| Interval-extension lemma | Lean-certified |
| Four-term base [343868, 2·10⁶] | Lean-certified |
| Four-term base [343868, 3·10⁸] | Exact C computation (`four_base.c`), not Lean-certified |
| Analytic side | Published theorem (Grenié–Molteni), audited from the arXiv text, plus certified interval arithmetic (`grh_final.py`) |

It is **not** claimed as a Lean theorem. Neither the analytic input nor the 3·10⁸ base is formalised.

## 1. The window (from the Lean statement)

`seven_of_prime n m r₁ r₂ r₃` requires the following, with p = 2m+1 prime and p ≥ 5:
- three distinct residues rᵢ < p with p | rᵢ³ − rᵢ − 6n;
- `hlo`: p·T(m) + Q(⌊2p/3⌋) ≤ n;
- `hhi`: n ≤ p·T(m) + p·T(m+1).

Here p·T(m) = p(p² − 1)/8 exactly, and T(m) + T(m+1) = (m+1)², so `hhi` reads n ≤ p(p+1)²/4.

**Sufficient conditions:**
- `hhi` ⇐ p³/4 ≥ n ⇐ p ≥ A(n) := (4n)^{1/3}.
- `hlo` ⇐ p³/8 + (2p/3)³/6 ≤ n (since Q(k) ≤ k³/6 and ⌊2p/3⌋ ≤ 2p/3) ⇐ p ≤ B(n) := (648n/113)^{1/3}.

B/A = (162/113)^{1/3} ≈ 1.1276. These directions were checked with exact integer arithmetic on 2000 random n ∈ [10¹⁹, 10³⁰], with 0 failures (`checks.py`).

| n | A | B | width B − A |
|---|---|---|---|
| 10¹⁹ | 3.41995e6 | 3.85625e6 | 4.363e5 |
| 10²⁸ | 3.41995e9 | 3.85625e9 | 4.363e8 |
| 10³⁴ | 3.41995e11 | 3.85625e11 | 4.363e10 |

## 2. Field cases

- **Reducible.** f_n is monic, so a rational root is an integer x with x³ − x = 6n. Then n = Q(x) is tetrahedral (one term).
- **Irreducible.** The polynomial discriminant is Δ = −4(−1)³ − 27(6n)² = 4 − 972n² < 0, never a square. So the Galois group is S₃ and n_L = 6, with K the cubic field and F = Q(√Δ).
  - d_L = d_K²·d_F, |d_F| ≤ |d_K|, and |d_K| divides |Δ| (polynomial versus field discriminant differ by an index square).
  - Hence |d_L| ≤ |Δ|³ < (972n²)³. Equality can occur when Δ is squarefree, so this is not slack in the worst case.
- **Usable prime.** p is usable when p ∤ Δ and Frob_p = id. For p ∤ Δ, Dedekind's criterion turns Frob_p = id into three distinct roots of f_n mod p.
  - Primes dividing Δ that are unramified in L are excluded separately.
  - There are at most log|Δ|/log A primes > A dividing Δ; each is charged log B.

## 3. The analytic estimate (audited: `../grh_audit.md`)

**Source.** Grenié–Molteni, *An explicit Chebotarev density theorem under GRH*, arXiv 1709.07609v3, J. Number Theory (DOI 10.1016/j.jnt.2018.12.005), **Theorem 1.1**.
- **Hypothesis:** RH for ζ_L.
- **Statement:** for L/K Galois with group G and conjugacy class C, for all x ≥ 1,
  |(|G|/|C|)·ψ_C(x) − x| ≤ √x[(log x/(2π) + 2)·log Δ_L + (log² x/(8π) + 2)·n_L].
- **Conventions:** natural logs; Δ_L = |d_L|; ψ_C counts unramified prime powers with Frobenius in C.
- **Our use:** K = Q, C = {id}, |G|/|C| = 6.

**Lower bound for θ_use(A,B]** (sum of log p over usable p ∈ (A,B]):

θ_use ≥ [B − A − E(B) − E(A)]/6 − log 4·(√B + B^{1/3}·log₂B) − (log|Δ|/log A)·log B,

where:
- E is the right-hand side of Theorem 1.1, with log Δ_L ≤ 3 log(972n²);
- the second term removes prime powers p^k ≤ B with k ≥ 2, using Chebyshev's elementary θ(y) < y·log 4;
- the third term removes unramified primes dividing Δ.

A smoothed estimate (Grenié–Molteni, Math. Comp. 85 (2016) 1875–1899) does **not** help in this range. Per the audit it loses about B^{3/4}(log Δ)^{1/2}, versus √B·log²B for the cumulative bound.

**Signs** (mpmath interval arithmetic, outward rounding, `grh_final.py`):

| n | lower bound for θ_use |
|---|---|
| 10¹⁹ | −7.696e5 (fails: error ≈ 1.8× the main term) |
| 10²⁸ | +2.493e7 |
| 10³⁴ | +6.619e9 |

The sign change is at n ≈ 10^26.7146 ≈ 5.18·10²⁶. At N* = 6·10²⁶ the lower bound is +5.83e5 (certified interval).

**All n ≥ N*.** Substitute y = log A, so n = A³/4.
- **Main term:** (B − A)/(6A) is a positive constant.
- **E(B)/A and E(A)/A:** of the form e^{−y/2}·(polynomial in y with nonnegative coefficients, degree ≤ 2), because log Δ_L ≤ 18y + 3 log 972 − 6 log 4 and log B = y + log 1.1276. Each term y^j·e^{−y/2} with j ≤ 2 decreases for y > 4.
- **Prime-power term over A:** √B/A and B^{1/3}·log B/A both decrease for y > 3.
- **Excluded-prime term over A:** (6 + c/y)(y + c₁)·e^{−y}, which decreases for y > 1.

So lower/A is increasing for y ≥ 6. At N*, y ≈ 21.0, so positivity at N* implies positivity for every n ≥ N*. A grid sweep 10^26.8 … 10^40 agrees (`checks.py`).

**Conclusion.** Under GRH, for every n ≥ 6·10²⁶ there is a usable prime p in (A, B]. With p = 2m+1 and its three roots, `seven_of_prime` applies.

## 4. Finite side (`invert.py`, exact integers)

| Four-term base [343868, B] | Seven-term coverage reaches |
|---|---|
| B = 2·10⁶ (Lean-certified) | 2.755·10¹⁹ |
| B_min = 248,019,763 | 6.0003·10²⁶ (B_min − 1: 5.9985·10²⁶) |
| B = 3·10⁸ (`four_base.c`, exact bitset; 1215 tetrahedral numbers; 0 misses; 16 s) | 1.141·10²⁷ |
| B = 4·10¹⁰ (Chou–Deng range; exact published statement **not** verified) | 1.70·10³⁴ |

Our own computation suffices; Chou–Deng is not needed.

## 5. What remains for a Lean theorem

1. **Certify the four-term base up to 2.48·10⁸ in Lean.** The current kernel-bitmask method peaks at about 4 GB at 2·10⁶ and would not scale 124×. Needed: a windowed certificate scheme (e.g. per-window bitmasks for n − Q(a) using a smaller three-term mask), or another kernel-efficient method.
2. **The analytic side.** Formalising explicit Chebotarev under GRH is far out of reach. The realistic Lean deliverable is a conditional theorem with an elementary hypothesis:
   `SplitPrimeHyp : ∀ n ≥ 6·10²⁶, ∃ p prime, A(n) ≤ p ≤ B(n), x³ − x − 6n has 3 distinct roots mod p`, implying `∀ n, SumOfAtMost 3 7 n`.
   This mirrors `LinnikHyp`. This document shows that GRH plus Grenié–Molteni Theorem 1.1 implies `SplitPrimeHyp`.

**The single item most likely to change the verdict:** a Lean-feasible certificate for the four-term base up to 2.48·10⁸. That turns "under GRH, every n is a sum of seven" into a Lean theorem conditional only on the explicit elementary hypothesis above.
