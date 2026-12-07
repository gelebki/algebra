# Frontier round: what each route proves, the shift lemmas, and where the analytic route stops

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only.
- **[paper]**: a published result, read from the source.
- **[comp]**: an exact computation, not formalized.
- **[open]**: unproved.

Nothing below proves Pollock or all-n seven.

## 1. Audit: what each route actually proves

| Route | Statement | Bound or hypothesis | Where it stops |
| --- | --- | --- | --- |
| `SevenBridge.seven_upto_B` | every `n ≤ 600034713267865034226469569` is a sum of ≤ 7 | [Lean], unconditional, finite | three interval extensions from the 4-term base `[343868, 248019763]` |
| `WatsonEight.eight_large` (+ small `n`) | every `n` is a sum of ≤ 8 | [Lean], unconditional, all `n` | the classical result (Watson 1952) |
| `Uniform.Broad99.broad99` | ≥ 99% of `[50g³, 400g³)`, dyadic `g ≥ 2^19`, are sums of ≤ 7 | [Lean], unconditional density | exceptions exist for a fixed pool (`pool_defeated`) |
| `AlmostFour` / `AlmostFive` | density of `n` not sums of ≤ 4 (resp. 5) → 0 | [Lean], `o(1)` only | the singular-series tail `tail4_small` has no rate |
| `Sevens.sevens_of_linnik` | `∃ N₀, ∀ n ≥ N₀`, sum of ≤ 7 | **hypothesis `LinnikHyp 1009 1021 1033 7`** (Linnik–Malyšev ternary theorem); `N₀` non-explicit | the ternary theorem is not formalized |
| `VietaSeven.seven_of_split` / `seven_of_prime` | `n` is seven-term if `x³ − x − 6n` splits mod a suitable `v` in a size window | [Lean], pointwise criterion | existence of `v` for every `n` (`SplitPrimeHyp`, GRH on paper) |
| `SevenBridge.seven_all_of_splitPrime` | all `n`, given `SplitPrimeHyp` | [Lean], conditional | GRH + Grenié–Molteni on paper only |
| `Uniform.PoolObstruction.pool_defeated` | any finite prime pool misses a CRT class | [Lean] | obstruction to fixed-pool constructions |
| REPORT9 | `SEL(U)` false; first counterexample `B + 4` | [comp] | obligation `EQ` (divisor in a window) is [open] |

There is **no** unconditional all-n Lean theorem for seven. The four kinds of statement stay distinct:
- the finite theorem (`seven_upto_B`);
- the 99% count (`broad99`);
- the paper-level eventual theorem (Brady 2016 Theorem 1, effective constant never computed for `Q`);
- the conditional Lean tails (`sevens_of_linnik`, `seven_all_of_splitPrime`).

## 2. Route A: the shift lemmas [Lean] (`lean/Proofs/TwoShift.lean`)

- **`fiber_le_divisors`.** For `2 ≤ a ≤ b`, `6(Q(a) + Q(b)) = s(s² − 3ab − 1)` with `s = a + b`. So `s | 6m`, and
  `s` together with `m` determines the pair (`pair_inj`). Each pair sum `m` has at most `τ(6m)` unordered pairs.
- **`two_shift_count`.** `|P_K|^j ≤ |S_K|^j · C_j · (12Q(K) + 1)`, with `C_j = (j!·2^j)^(2^j)` from
  `Divisor.divisor_bound`. So there are `≫_j K^(2 − 3/j)` distinct pair sums.
- **`exceptional_translates`.** If `n` is not a sum of `s + 2` and `2Q(K) ≤ n`, then
  `E_s(n) ≥ |S_K|`.
- **Three-shift (user's lemma).**
  - **`ordered_pairs_le`** (exact): `(L − 1)² ≤ 2·D·|S_L|`, where `D` is the largest `τ(6m)` over the pair
    sums.
  - **`three_shift_card`** (exact): if `2Q(L) < C(P+1, 2)`, the translates `Q(a) + S_L` for `P ≤ a < 2P` are
    disjoint, so `|S3(P, L)| = P·|S_L|`. This uses `Q(a+1) − Q(a) = C(a+1, 2)`.
  - **`three_shift_exceptions`**: if `n` is not a sum of seven and `Q(2P) + 2Q(L) ≤ n`, then
    `P·|S_L| ≤ #{r ≤ n : r not a sum of ≤ 4}`.
  - **`pair_sums_asymp`**: `(L − 1)^(2j) ≤ 2^j·C_j·(12Q(L) + 1)·|S_L|^j`. With `L = ⌊P^(2/3)⌋`, the
    three-shift set has `≫ X^(7/9 − ε)` elements, `X ≍ P³`.
  - Numeric check [comp], `L = 5 … 60`: `|S3| = P·|S_L|` exactly, and all elements lie below `Q(2P) + 2Q(L)`.
- **Novelty.** This is a standard diminishing-ranges argument (Davenport). For cubes, Davenport's method gives
  more (`≫ X^(47/54)` sums of three cubes). We claim no priority for tetrahedral numbers and did no further
  literature search on this point.

**Consequence.** Any of these would give an eventual result.

| Target | Gives | Mechanism |
| --- | --- | --- |
| `E_4(X) ≪ X^(7/9 − δ)` | eventual seven | three shifts |
| `E_5(X) ≪ X^(2/3 − δ)` | eventual seven | two shifts |
| `E_4(X) ≪ X^(2/3 − δ)` | eventual six | two shifts |

None follows from the Lean `o(X)` results.

## 3. Route A: the first failing bound

**Literature [paper].** Kawada–Wooley, *Relations between exceptional sets for additive problems* (arXiv
1001.2495), Theorem 1.4, give the cube records:
- `E_4 ≪ N^(37/42 − τ)`, `E_5 ≪ N^(5/7 − τ)`, `E_6 ≪ N^(3/7 − 2τ)`;
- with `τ⁻¹ > 2982 + 56√2833`, so `τ < 1.7·10⁻⁴`.

Even for cubes, the shift targets are out of reach:
- three-shift seven needs exponent `7/9 = 0.7778` for `E_4`; the record is `37/42 = 0.8810`, a gap of `0.103`;
- two-shift seven needs `2/3` for `E_5`; the record is `5/7`, a gap of `1/21`;
- one shift needs `1/3` for `E_6`; the record is `3/7`, a gap of `2/21`.

For `Q`, no such power-saving bounds are known to us.

**The Lean machinery (`FourWinFinal` / `FourErrFinal`).**
- Window `[t³⁰, (4/3)t³⁰)`, so `X ≍ t³⁰`. Main term `J ≥ t⁶/640` (`J0_le`).
- Mean-square error `Σ‖E‖² ≤ M·w^25104` with `w = t^(1/600)` (`err_final`), i.e. `t^41.84`.
- Bessel then gives at most about `t^(41.84 − 12) = t^29.84 = X^0.9947` zeros per window. That assumes a uniform
  singular-series lower bound, which `tail4_small` supplies only with an `ε`.

**First failing inequality (global route).** Getting `E_4 ≪ X^(7/9 − δ)` this way needs
`Σ‖E‖² ≤ t^(12 + 70/3 − δ') = t^(35.33 − δ')`. The proved exponent is `25104/600 = 41.84`. The required
inequality `41.84 ≤ 35.33` is false by `6.51` in the exponent of `t`, i.e. `X^0.217`.

**The weighted, translate-uniform target fails at the first step.** Positivity of
`#{n = x + s₄ : x ∈ S3, s₄ ∈ 4-box}` for each `n` needs `∫_minor |F₄G| = o(t⁶|S3|)`. The available mean values
give:
- `∫|F₄|² ≈ Σ r₄(m)² ≈ t³⁰·t¹² = t⁴²`;
- `∫|G|² = |S3|`.

Cauchy–Schwarz then gives `t²¹|S3|^(1/2)`, and this is `≤ t⁶|S3|` only if `|S3| ≥ t³⁰ = X`. The three-shift
set has `|S3| ≍ X^(7/9)`, so Cauchy–Schwarz misses by `X^(2/9)`.

Closing that gap needs a pointwise seven-variable cubic circle method with three diminishing ranges. For cubes,
pointwise seven by the circle method alone is not known; Vaughan's circle-method result is for eight cubes, and
seven cubes rests on Linnik's ternary-form argument. A global `L²` bound cannot localize the exceptions to
`n − S3`.

## 4. Route B: algebraic replacement for the fixed pool (status)

- `pool_defeated` [Lean] stands: any fixed pool has a defeated CRT class, and `narrow_pool_defeated` places
  one in a band once `i ≥ 4800`.
- **Mixed centres (`seven_of_mixed`).** The `4bud` term frees the divisibility mod `h`, but the remaining
  quotient must be an exact square `y² ≤ h²`.
  - The user's finite test: `b = d = 1`, dyadic `h`, 100,000 indices from the lower crossing, `u` and
    `u + j(h/4)` for `j = −2 … 2`. On `B + 4` and both REPORT9 regressions it made 217931, 206376 and
    202248 admissible checks, with no square. That is a negative test for that choice only.
  - REPORT6: survivors certified at `i ≤ 16`, none at `i = 20` within the search box.
  - **First unproved step:** a uniform theorem guaranteeing a square value of the residual quotient, a single
    binary condition. No such representation theorem is known. Varying `b` and `d` gives other binary
    conditions of the same kind.
- **Target-dependent modulus (`seven_of_split` / `seven_of_root`).**
  - Root size is handled by Vieta (`vieta_small`: least root `≤ 2v/3`). Residual bounds are the stated window
    `v·T(m) + Q(⌊2v/3⌋) ≤ n ≤ v·T(m) + v·T(m+1)`.
  - **First unproved step:** existence, for every `n`, of `v` in that window with `x³ − x − 6n` split mod `v`.
    That is Chebotarev in the cubic field of discriminant about `972n²` at height `D^(1/6)`, beyond Burgess.
    This is `SplitPrimeHyp`.

## 5. Route C: effective overlap (status)

- `Sevens.lean` uses `LinnikHyp` for `1009x² + 1021y² + 1033z²`, `s = 7`, with non-explicit `M₀`.
- Brady's explicit Theorem 4 (form `83x² + 91y² + 99z²`, two targets `m`, `m′` to avoid one exceptional
  character) has threshold `e^(6.6·10⁶)`. The paper's octahedral cutoff `e^(10⁷)` is not a tetrahedral one.
- **Lower bound on any cutoff from this route.** A tetrahedral version needs the ternary input at
  `m ≍ n/t³`, so its cutoff cannot fall below the ternary threshold in `m`. We did not trace the full tetrahedral
  constants.
- **Reach of interval extension** [comp] (`extend_reach.py`; the Lean chain reproduces `B` exactly):

| Base | 5 terms up to | 6 terms up to | 7 terms up to |
| --- | --- | --- | --- |
| Lean 4-term base `2.48e8` | `1.84e12` | `1.18e18` | `6.03e26` (= `B`) |
| Chou–Deng 4 terms to `4e10` | `3.77e15` | `1.09e23` | `1.70e34` |
| 5 terms to `4.71e20` (2024, under stated assumptions) | — | `4.82e30` | `4.99e45` |

  Against `e^(6.6·10⁶) ≈ 10^2866344`, the gap is about 2.9 million orders of magnitude.
- **First estimate preventing overlap:** the Linnik/Siegel–Tatuzawa threshold for the ternary representation,
  Brady's Theorem 4.
- **Two squarefree targets.** Brady already uses `m`, `m′` to dodge one possible exceptional character. It
  removes the Siegel-zero ineffectivity but not the size of the threshold.

## 6. Deliverables of this round

- **[Lean]** `TwoShift.lean`:
  - two-shift: `fiber_le_divisors`, `two_shift_count`, `exceptional_translates`;
  - three-shift: `ordered_pairs_le`, `three_shift_card`, `three_shift_exceptions`, `pair_sums_asymp`.
- **[paper + exact arithmetic]** Route A's first failing bounds, stated in §3 above:
  - `E_4`: needed exponent `7/9`, record for cubes `37/42`, Lean `o(1)`;
  - Bessel exponent: proved `41.84`, required `35.33`;
  - weighted mean value: the Cauchy–Schwarz route needs `|S3| ≥ X` but has `X^(7/9)`.
- **[comp]** Interval-extension reach table and the overlap gap.
