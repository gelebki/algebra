# The bounded norm step for the dyadic six-term family

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[comp]**: exact computation, not formalized.
- **[proof]**: an argument given here.
- **[paper]**: a published theorem, used but not re-proved here.

Starting point: REPORT14 at `fe38877`. The billion-target scan was not extended. No all-n six-term theorem is
claimed. All earlier Lean files are unchanged; this round only adds files.

**Setting.**
- Room scale `h = 2ᵉ`, with `2h³ − h ≤ n ≤ 16h³` (Lean `dyadic_candidate`).
- Free pair `(a, b)`, with `b = 2u + 2kh` from the dyadic lift, and quotient `M = (n − 4Q(h) − Q(a) − Q(b))/h`.
- Write `n′ = n − 4Q(h)` and `ν = n/h³`.

## 1. The modular lemma [Lean] (`lean/Proofs/TwoCubesMod.lean`)

**`TwoCubes.two_F_cover`:** for every `m ≥ 1` and every `r`, there are `0 ≤ u, v < m` with
`Q(6u) + Q(6v) ≡ r (mod m)`.

The argument as proposed is correct. Formalized:
- **`p = 2, 3` (`lift23`):** `F(u + y) = F(u) + y(108u² − 1) + y²(108u + 36y)` and `p ∣ 36`, so `u ↦ u + w·pᵏ`
  lifts. One copy of `F` is already surjective modulo `pᵏ`.
- **`p ≥ 5`, image size (`two_image_gt`):**
  - Collisions of `f(x) = x³ − x` lie on `x = y` or on the conic `x² + xy + y² = 1` (`coll_card_le`).
  - Instead of the exact count `p ∓ 1`, the formal proof bounds the conic by `p + 2` (`conic_card_le`): the map
    `(x, y) ↦ y/(x − 1)` is injective off `x = 1`, and `x = 1` gives only `y ∈ {0, −1}`. If two points shared
    the slope `t`, then `1 + t + t² = 0` together with `t² = 1` would force `3 = 0`.
  - Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) then gives `p² ≤ |Im|·(2p + 2)`, so `2|Im| ≥ p + 1`.
- **Two copies cover `𝔽_p` (`fp_cover`).** A critical `x` (with `3x² = 1`) is replaced by `−2x`: then
  `f(−2x) − f(x) = −3x(3x² − 1) = 0` and `f′(−2x) = 3 ≠ 0`.
- **Lifting:** Hensel (`hensel`), division by the unit 6 (`cov_prime_pow`), and CRT (`cov_mul`).
- **[comp]** `modlemma.py`: covering holds for every `m ≤ 1500`; for `5 ≤ p ≤ 3000`, `|Im| ≥ (p + 1)/2` and every
  value has a nonsingular preimage.

**Cost [proof].** The lemma's witnesses are `a = 6u`, `b = 6v` with `u, v < m`, so `Q(a) + Q(b)` can be as large
as `2Q(6m) ≈ 72m³`.
- To control `M` modulo `L` you need `m = hL`. The guaranteed witness can then reach `72h³L³`, while the room
  scale allows only `n′ ≤ 16h³`. For every `L ≥ 1` the guarantee lands outside the budget.
- Even for `L = 1` the dyadic lift is better: `b = 2u < 2h` versus `b = 6u < 6h`.
- Restricting `b` to multiples of 6 divides the candidate count by 3. Section 3 shows that loss is fatal for the
  counting.
- So the lemma is proved, but it cannot be used with the corridor budget.

## 2. A bounded norm lemma [Lean] (`lean/Proofs/SixNorm.lean`)

**`Weyl.sos_of_norm_cond`:** if `M ≡ 1 (mod 4)` and no prime `p ≡ 3 (mod 4)` with `p² ≤ M` divides `M`, then
`M = x² + y²`.

Proof:
- A prime `q ≡ 3 (mod 4)` dividing `M` must have `q² > M`, so `M = qm` with `m < q`.
- Every prime factor of `m` is then `≡ 1 (mod 4)` (`mod4_of_prime_factors`), so `M ≡ 3 (mod 4)`, a
  contradiction.
- Mathlib's `Nat.eq_sq_add_sq_iff` finishes.

**`Weyl.six_of_norm`:** if `n = 4Q(h) + hM + Q(a) + Q(b)` with `M ≤ h²` and `M` satisfying the criterion, then
`SumOfAtMost 3 6 n`. The bound `M ≤ h²` makes the box `s, t ≤ h` automatic.

So all-n six reduces to: for every `n > 15 059 275 044 026` (Lean `six_upto`), some candidate pair `(a, b)` at
some dyadic scale has a quotient in `(0, h²]` meeting the criterion.

**Data [comp]** (`corridor.c`). At the room scale, the counts of distinct `M ∈ (0, h²]`:

| h | ν ≈ 2.1 | ν = 4 | ν = 8 | ν = 15.9 |
| --- | --- | --- | --- | --- |
| 2⁸ | 188 (13 suff.) | 130 (12) | 103 (8) | 86 (11) |
| 2¹⁰ | 775 (62) | 513 (27) | 411 (35) | 301 (29) |
| 2¹² | 3160 (358) | 2117 (158) | 1531 (129) | 1212 (112) |
| 2¹⁴ | 12486 (910) | 8444 (597) | 6266 (442) | 4872 (315) |

"suff." counts the quotients meeting the Lean criterion.

Sampling 1501 targets over each whole room interval `[2h³, 16h³)`:
- `e = 6`: 102 targets have no sufficient quotient.
- `e = 7`: 14 targets.
- `e = 8, 9, 10`: none. The minimum number of hits is 1, 3 and 10 respectively.

## 3. Distribution of the actual candidates, and where the proof stops

### 3a. One prime: the uniform model is false; a curve-count law fits [comp + proof]

**Counterexample to uniformity.** At `n = 9 235 897 674 095` (`h = 2¹⁴`, N = 16695 candidates):
- The classes of `M mod 7` range from **0.43·N/7 to 1.84·N/7** (41σ).
- `mod 11`: from 0.54 to 1.90 times N/11.
- Classes mod 3, 8 and 16 are close to uniform.

**Law.** For `p ≥ 5`, with `N_p(c) = #{(x, y) ∈ 𝔽_p² : Q(x) + Q(y) = c}`:

  `P(M ≡ r mod p) = N_p(n′ − h·r)/p²`.

Fit (`predict.py`), χ² against degrees of freedom:

| p | χ² | dof |
| --- | --- | --- |
| 7 | 5.3 | 6 |
| 11 | 8.2 | 10 |
| 19 | 10.5 | 18 |
| 23 | 33.8 | 22 |

The heuristic behind the law: `(a mod p, b mod p)` behaves as uniform and independent of the 2-adic lift.
`6(Q(x) + Q(y)) = x³ − x + y³ − y` is a plane cubic.
- **[paper] Hasse–Weil:** for nonsingular `c`, `|N_p(c) − p| ≤ 2√p + O(1)`. Each class density is therefore
  `(1 + O(p^{−1/2}))/p`, with a **target-dependent** sign.
- **Sieve density:** the density of `p ∣ M` is `ω(p)/p` with `ω(p) = N_p(n′)/p = 1 + O(p^{−1/2})`. That is
  dimension 1/2 over `p ≡ 3 (mod 4)`.
- The local product `∏(1 − ω(p)/p)(1 − 1/p)^{−1}` converges uniformly in `n`, since `Σ|ω(p) − 1|/p ≪ Σ p^{−3/2}`.
- So the correct main term is `N·𝔖(n)·(log h)^{−1/2}`, with `𝔖(n)` bounded above and below.

### 3b. Products of primes [comp]

The product law fits:

| d | N/d | χ²/dof |
| --- | --- | --- |
| 7·11 | 217 | 1.17 |
| 7·11·19 | 11.4 | 1.40 |
| 7·11·19·23 | 0.5 | breaks down (the outlier deviation reaches 14σ) |

So empirically the law holds up to about `d ≈ N/10`. Beyond `d ≈ N` it cannot hold: there are more classes than
candidates.

### 3c. What can be proved about the error term [proof]

- **Reduction.** The one-prime law is equivalent to joint equidistribution of `(a mod p, u(a) mod p)`, where `u(a)`
  is the 2-adic root of `Q(2u) ≡ n′ − Q(a) (mod h)`. By REPORT14's `Q_shift_two_h`, the root depends only on
  `a mod 2h`. So this is equidistribution modulo `p` of the points of the 2-adic curve `Q(x) + Q(2y) ≡ n′ (mod 2ᵉ)`
  in a box covering one period.
- **Unconditional.** Detect the curve with characters mod `h` and the class with `e(ℓy/p)`. Cauchy–Schwarz plus
  Parseval bounds the error by `(1/h)(h·E_a)^{1/2}(h·h)^{1/2} = O(h)`, where `E_a ≍ h` is the collision count of
  `Q` mod `h`. That is the size of the main term `N/p`. **No error term with a saving is proved, not even for one
  fixed prime.**
- **Conditional.** Square-root cancellation in the twisted 2-adic curve sums (plausible by 2-adic stationary phase,
  not proved) would give error `O(h^{1/2+ε})` per class. That supports moduli `d ≤ h^{1/2−ε}`, i.e. a level
  `θ = 1/2`.

### 3d. The first failing inequality

Let `z` be the sifting limit, `D` the level, and `N ≈ κ(ν)h` the number of distinct candidates. The
half-dimensional β-sieve lower bound needs `s = log D / log z > 1`.

**(i) Sifting to `√M` (the proposed sufficient condition).** Here `z = √(max M) = h`.
- A sequence of `N` terms carries no information at moduli above `N`, so `D ≤ N`.
- Measured: `N/z = κ(ν) ∈ [0.30, 0.77]` for `M ≤ h²`, for `h = 2⁸ … 2¹⁴`.
- So `s < 1`. **This fails by counting, whatever the distribution. It is the corridor failure.**
- Widening the corridor to `M ≤ 2h²` (the largest possible box for equal centres) gives `N/z ∈ [0.42, 0.98]`.
  But the box is no longer automatic: only 40–58% of the two-square quotients in `(h², 2h²]` have a
  representation with `s, t ≤ h`. That is a further loss of at most 2×, on top of the parity condition.

**(ii) Sifting to `M^{1/3}`, with a Chen-type switching for `M = pq·m`, `p, q ≡ 3 (mod 4)`, `p, q > M^{1/3}`.**
- Counting is no longer an obstacle: `z = h^{2/3} < N`.
- The requirement becomes a level `θ > 2/3`. Available: `θ = 0` unconditionally, and `θ = 1/2` under
  square-root curve bounds.
- **First failing inequality: `1/2 > 2/3`. This is the distribution failure of the norm argument**, separate from
  the corridor.

### 3e. Structured alternative: centres `h` and `2h` [proof + comp] (`corridor2.c`)

  `n = 2Q(h) + 2Q(2h) + h(s² + 2t²) + Q(a) + Q(b)`, with `|s| ≤ h`, `|t| ≤ 2h`.

The modulus is still `h`, so the dyadic lift is unchanged.

- **Norm criterion.** `M = x² + 2y²` iff every prime `≡ 5, 7 (mod 8)` has even exponent. The sufficient
  analogue: `M ≡ 1, 3 (mod 8)` and no prime `≡ 5, 7 (mod 8)` with `p² ≤ M` divides `M`. The same proof works with
  the subgroup `{1, 3}` of `(ℤ/8)^×`. This is dimension 1/2 again.
- **Box.** It is automatic iff `M ≤ h²`: then `s ≤ √M ≤ h`, and `t ≤ √(M/2) ≤ 2h` holds up to `8h²`.
- **Counting** (`h = 2¹²`):

  | ν | corridor `M ≤ h²` | corridor `M ≤ 9h²` |
  | --- | --- | --- |
  | 4 | `N/z = 1.094` | — |
  | 8 | 0.448 | `N/z = 1.07`; 74% of represented quotients in the box |
  | 15.9 | 0.316 | `N/z = 1.10`; 60% in the box |

  The base is `n − 3h³` instead of `n − (2/3)h³`. When the base is about `h³`, the corridor `(0, h²]` takes in the
  whole triangle `Q(a) + Q(b) ≤ base`, and `N` peaks at about `1.1h`.
- **What it fixes:** the counting barrier, but only for `ν ≈ 4`. The offsets `(1 + c³)/3` for centres `(h, ch)`,
  `c = 1, 2, 3`, leave gaps in every factor-8 dyadic period (for example `ν ∈ [2, 3.7)` and `[4.3, 10)`).
- **What it costs:** nothing in the lift. It does not change the required level (`θ > 2/3` with switching, and
  `D > z ≈ N` without).

## 4. Status

**Proved (Lean):**
- `two_F_cover` (the modular lemma);
- `sos_of_norm_cond` and `six_of_norm` (the bounded norm criterion and its six-term consequence);
- together with REPORT14's `dyadic_candidate`, `room` and `six_all_of_dyadic`.

**Quantified obstruction:**
- **Counting:** the corridor `M ≤ h²` supplies `N ≈ κ(ν)h < h = √(max M)` candidates, so sifting to `√M` is
  impossible at any level. Equal-centre and `(h, 2h)` data agree, except near `base ≈ h³`.
- **Distribution:** the correct one-prime law is the curve-count law (not uniform). Error terms are unproved even
  for a single prime, and the best conditional level, 1/2, is below the 2/3 needed after switching.

**What would close the gap.** An equidistribution theorem for the lifted candidates, in the curve-count law, at
level `h^{2/3+δ}` and uniform in `n`, together with an effective switching bound. That would give six for all
`n ≥ N₀`. An all-n result would then also need `N₀ ≤ 15 059 275 044 026`, the Lean `six_upto` bound. No such
cutoff exists yet.

## Files

- `research/sixes/norm/`:
  - `modlemma.py`;
  - `corridor.c` (`stats`, `dist`);
  - `corridor2.c` (centres `(h, ch)`);
  - `predict.py` (the curve-count law, prime and composite moduli).
- `lean/Proofs/TwoCubesMod.lean`, `lean/Proofs/SixNorm.lean`, both imported in `Proofs.lean`.
