# A finite template table for seven tetrahedral numbers: reduction, table, and its first genuine hole

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[proof]**: an argument given here, not formalized.
- **[comp]**: exact integer/rational computation (scripts in this directory).
- **[paper]**: published, not re-checked here.

The five-term conjecture, and the stronger claim that exactly 241 numbers need five, are separate statements and
are not used anywhere below.

## 0. Outcome

- The table is **not complete**. The first genuine hole is an interior cell, robust to all endpoint corrections and
  reached by targets at every scale `h = 2ᵏ`, `k ≥ 12`:

  `ν = n/h³ ≈ 17/16`, `t = r₀/(2h) ≈ 1/128`, `R₀ ≡ 6 (mod 8)`, any even `r₀`.

  Here 11 table shots are geometrically valid, and every one lands in a residue class on which its representation
  criterion is false for every member.
- The blocking step is exactly the step where Brady chooses the lift `u mod 16T` (§4). Our proved-criterion rows
  have windows too short for that step, by a constant factor of about 683.
- **Proved [Lean]:** the template reduction with integrality, the automatic box, nonnegative indices and seven terms;
  the elementary reductions of rows (1,1,2) and (1,2,2) to three squares; and the kernel-checked `M ≡ 3 (mod 8)`
  instances.
- **No all-n seven theorem is obtained, and the table supplies no tail threshold.**

## 1. The reduction [Lean] (`lean/Proofs/Template.lean`)

Let `h = 2ᵏ` and let `r` be the even lift (`0 ≤ r < 2h`, `Q(r) ≡ n mod h`; it exists and is unique by
`dyadic_lift`, REPORT14). Set `R = (n − Q(r))/h`. For a template `(a, b, c)` write `A = Σa³`, `B = Σa`,
`m = min(a, b, c)`, and `M = R − (h²A − B)/3`.

- **`three_dvd_template`:** `3 ∣ (2ᵏ)²A − B`, because `4ᵏ ≡ 1 (mod 3)` and `a³ ≡ a (mod 3)`. So `M` is an integer.
- **`seven_of_template`:** if `M = ax² + by² + cz²` and `M ≤ m³h²`, then:
  - `ax² ≤ M ≤ m³h² ≤ a³h²`, so `|x| ≤ ah`, and likewise `|y| ≤ bh`, `|z| ≤ ch` (`abs_le_of_template`);
  - all seven indices `r`, `ah ± x`, `bh ± y`, `ch ± z` are `≥ 0`;
  - `Q(ah + x) + Q(ah − x) = 2Q(ah) + ah·x²` (`pair_even`) and `3·2Q(ah) = (ah)³ − ah` give
    `n = Q(r) + Σ pairs`, so `SumOfAtMost 3 7 n`.

  `M ≥ 0` is automatic from the representation.
- **`rep112`:** `2M = p² + q² + w² ⇒ M = x² + y² + 2z²`. Some coordinate is even, the other two have the same
  parity, and one takes halves.
- **`rep122`:** `M = p² + q² + w² ⇒ M = x² + 2y² + 2z²`. Two coordinates have the same parity; take
  `y, z = (p ± q)/2`.
- **`seven_of_111_mod8`, `seven_of_122_mod8`:** the rows (1,1,1) and (1,2,2) with `M ≡ 3 (mod 8)`, via the
  repository's kernel-checked `threeSquares83`. The general Legendre theorem is not in Mathlib or the repository.

## 2. The table (`rows.py`)

Each row covers `R/h² ∈ [A/3 − B/(3h²), A/3 − B/(3h²) + m³]`. The criteria are Legendre's theorem [paper] plus
elementary reductions [proof]; `Q3(M)` means `M ≠ 4ˢ(8t + 7)`.

| base row | form | criterion (exact) | reduction | ρ-interval of `2ˢ·row` |
| --- | --- | --- | --- | --- |
| (1,1,1) | x²+y²+z² | `Q3(M)` | Legendre | `[8ˢ, 2·8ˢ]` |
| (1,1,2) | x²+y²+2z² | `Q3(2M)`, i.e. `M ≠ 4ˢ(16t + 14)` | `rep112` [Lean] | `[(10/3)8ˢ, (13/3)8ˢ]` |
| (1,2,2) | x²+2y²+2z² | `Q3(M)` | `rep122` [Lean] | `[(17/3)8ˢ, (20/3)8ˢ]` |
| (1,1,4) | x²+y²+4z² | `Q3(M)` and `M ≢ 3 (mod 8)` | [proof]: a three-square representation has an even coordinate iff `M ≢ 3 (mod 8)` | `[22·8ˢ, 23·8ˢ]` |
| (1,4,4) | x²+4y²+4z² | `Q3(M)` and `M ≡ 0, 1 (mod 4)` | [proof]: by parity mod 4 | `[43·8ˢ, 44·8ˢ]` |

- **Scaled rows** `2ˢ·(a, b, c)`, `s ≤ 3`: the criterion is `2ˢ ∣ M` and the base criterion holds for `M/2ˢ`.
- **Residues used [comp].** For each row, the classes `c mod 2ᴺ` on which the criterion holds for every member. A
  class is used only if `v₂(c) ≤ N − 3`, so that the valuation and the odd part mod 8 are constant on it. This is a
  finite sufficient subset, and no unbounded valuation is used. With `N = 6` the counts are 50, 55, 50, 42, 26 good
  classes out of 64 for the base rows, falling to 2–3 for the `s = 3` rows.
- **Lean-only subset.** `M ≡ 3 (mod 8)` for (1,1,1) and (1,2,2) (through `rep122`). Kernel-checked six-term rows
  for (1,1,2) and (1,4,4) would need further 8m+3 corollaries, not included here.

## 3. Coverage machinery and the first hole

**Exact formulas [proof + comp]** (`validate.py`: 48 000 checks, 0 mismatches). Targets are exactly the pairs
`(r₀, R₀)` with `r₀` even in `[0, 2h)` and `n = Q(r₀) + hR₀`. Write `ν = n/h³` and `t = r₀/(2h)`. A shot is a
choice of scale `i` (`h_i = h/2ⁱ`), lift `j` (`r = (r₀ mod 2h_i) + 2h_i·j`) and row; set `u = frac(2ⁱt) + j`.

- `R/h_i² = 8ⁱν − (4/3)u³ + u/(3h_i²)` exactly.
- The row condition is `G + (u + B)/(3h_i²) ∈ [0, m³]` with `G = 8ⁱν − (4/3)u³ − A/3`.
- Modulo `2ᴺ`: `R ≡ 2ⁱR₀ + 3⁻¹(⌊2ⁱt⌋ − j)(3r₀² − 1)` and `M ≡ R + 3⁻¹B`. These are exact once `h_i ≥ 2ᴺ`, using
  `3(Q(a + 2hs) − Q(a)) = hs(3a² + 6ahs + 4h²s² − 1)` and `h² ≡ 1 (mod 3)`.

**Coverage attempt [comp]** (`cover2.py`, exact rational cells, `K = 1`).
- Geometry alone is covered almost everywhere (`geomap.py`): every cell has a shot except near the `ν = K` edge, and
  cells with 1–3 shots are common.
- Residues are the failure. With `N = 5`, scales `≤ 2` and depth 6, about 60% of the residue-weighted measure is
  left uncovered.
- A further deepening run was stopped; per instruction it was not widened.

**The first interior hole [comp + proof]** (`holefind.py`, output in `interior_hole.txt`).

At the point `(ν, t) = (17/16, 1/128)` with `N = 6`, every shot (`i ≤ 3`, all `j`, all 20 rows) has `G` at distance
`≥ η = 1/200` from both `0` and `m³`. Also `t` is at distance `≥ 1/128` from every dyadic point of level `≤ 3`.
Exactly 11 shots are valid, and for **every** `R₀ ≡ 6 (mod 8)` (8 classes mod 64) and every even `r₀ mod 64`
(256 pairs) all 11 land in definitively bad classes:

| shot (i, j, row) | M mod 64 | why it fails |
| --- | --- | --- |
| (0, 0, (1,1,1)) | 7 | `M ≡ 7 (mod 8)`: Legendre exception |
| (1, 0, (2,2,2)) | 14 | `M/2 ≡ 7 (mod 8)` |
| (2, 0, (4,4,4)) | 28 | `M/4 ≡ 7 (mod 8)` |
| (3, 0, (8,8,8)) | 56 | `M/8 ≡ 7 (mod 8)` |
| (2, 1, (4,4,4)) | 7 | odd, `4 ∤ M` |
| (2, 3, (2,2,4)) | 49 | odd, `2 ∤ M` |
| (3, 1, (8,8,8)) | 35 | odd |
| (3, 2, (8,8,8)) | 14 | `8 ∤ M` |
| (3, 5, (4,8,8)) | 35 | odd |
| (3, 6, (4,4,8)) | 34 | `4 ∤ M` |
| (3, 7, (4,4,4)) | 33 | odd |

- The `j = 0` shots at scales 1–3 are the same decomposition as the main shot, with centres `h` (since `r₀ < 2h_i`):
  the same `7 (mod 8)` obstruction, rescaled.
- Every other valid shot is a `2ˢ`-scaled row. A lift changes `R` by `3⁻¹(3r₀² − 1)·Δj`, an odd multiple of `Δj`,
  so the divisibility `2ˢ ∣ M` fails.

**Robustness and reachability [proof].**
- Near the point: `|∂G/∂ν| = 8ⁱ ≤ 512`. For the relevant shots (`A/3 ≤ 8³ν`, so `u ≤ 7.5`),
  `|∂G/∂t| = 4u²·2ⁱ ≤ 1800`.
- The exact correction is `(u + B)/(3h_i²) ≤ 80·64/(3h²)`.
- Hence for `|Δν| ≤ 1/409 600`, `|Δt| ≤ 1/1 440 000` and `h ≥ 2¹²`, every shot keeps its status (valid or invalid)
  and its residue (`h_i ≥ 64`). The cell is a real obstruction to this table, not a discretization artifact.
- **Reachability**, following your construction: fix `k ≥ 12`, take `r₀ ≡ 0 (mod 64)` nearest `2ht = h/64` (so
  `r₀ = 2^{k−6}`), and `R₀ ≡ 6 (mod 64)` nearest `(17/16)h² − Q(r₀)/h`. The normalized errors are `0` in `t` and
  `≤ 64/h²` in `ν`.

**Exact witness** (`witness_k30.txt`): `h = 2³⁰`, `r₀ = 16 777 216`, `R₀ = 1 224 978 365 637 023 046`,

  `n = 1 315 311 291 740 716 525 613 481 984`.

The direct exact check of every table shot, with the exact criterion on the actual `M`, finds 0 successes.
Scales 4–16 give no successful shot either.

**Parametric family:**

  `F = {Q(r₀) + 2ᵏR₀ : k ≥ 12, r₀ even, |r₀/2^{k+1} − 1/128| ≤ 1/1 440 000, R₀ ≡ 6 (mod 8), |n/8ᵏ − 17/16| ≤ 1/409 600}`.

It has a positive proportion of each band. Members checked: `k = 13` (`n = 584 115 426 624`), 16, 20, 24, 30, 40, 60,
plus 8 random interior members at `k = 30`.

**Closest shots.**
- The main shot `(0, 0, (1,1,1))` is geometrically valid with margin (`M/h² = 1/16`). It is blocked only by
  `M ≡ R₀ + 1 ≡ 7 (mod 8)`, i.e. `R₀ ≡ 6 (mod 8)`.
- The closest geometric near-miss is `(1, 1, (1,2,2))`, with `M/h₁² = 1.4365` against the window `[0, 1]`.
- Scales `≥ 4` give no valid shots here: lifts land in windows of width `≤ 512` with spacing about `4u²`, which is
  large.

**Not a counterexample.** The witness `n = 584 115 426 624` (`k = 13`) is `≤ 2.75·10¹⁹`, so Lean's `seven_upto`
proves it is a sum of seven.

## 4. Why the table stalls, and the comparison with Brady

**Window obstruction [proof].**
- `j ↦ R_j mod 8` is a bijection on `j mod 8`, because `3r₀² − 1` is odd. So forcing `M` into a good class mod 8 at
  one scale needs up to 8 consecutive lifts.
- The lift moves `R/h²` by `(4/3)((τ + j)³ − τ³)`, up to `(4/3)·8³ ≈ 683` for `j < 8`, against a window of width
  `m³`.
- Every row with a proved criterion is `2ˢ·(1,1,1)`, `(1,1,2)`, `(1,2,2)`, `(1,1,4)` or `(1,4,4)`, with window
  `8ˢ`. But it also needs `2ˢ ∣ M`, i.e. control of `M mod 2^{s+3}`, i.e. `2^{s+3}` lifts. The ratio of shift to
  window is therefore about `(4/3)·512 ≈ 683` for every `s`.
- So **no table built from these rows can repair a bad residue by lifting within one scale**. Cross-scale shots
  supply only a few extra chances; the hole above shows they can all fail.

**Brady** (*Sums of seven octahedral numbers*, Z. Brady, J. London Math. Soc. 93 (2016), arXiv:1509.04316; read
via HTML v2, sections 1–5 verbatim) [paper].
- The corresponding step chooses `u ∈ [0, 144T]` with `α(u)` in a prescribed class mod `16T`. That gives 16 lifts,
  which force the quotient `m ≡ 3 (mod 4)`, with a second candidate `m′ ≡ 2 (mod 4)`.
- This is affordable because the template `(83, 91, 99)` has window `83³T²`. The lift range shifts the quotient by
  about `(2/3)·144³/4 ≈ 5·10⁵ < 83³ ≈ 5.7·10⁵`.
- The price: `83x² + 91y² + 99z²` is not regular. Brady proves a quaternion/Linnik-type representation theorem
  (his Theorem 4: one of `m, m′` is represented once `m, m′ > e^{6.6·10⁶}`), which gives `N₀ = e^{10⁷}` for
  octahedral numbers.
- **Brady's Theorem 1** (any odd integer-valued cubic taking at least two values mod every prime, not of the form
  `x³ + 6kx`) appears to include `Q(x) = (x³ − x)/6`. That would give seven tetrahedral numbers beyond an
  effectively computable, unstated and presumably enormous constant. This was not verified against the full text
  (sections 6 and later were not read verbatim).

**The single blocking class, side by side.**
- Ours: `R₀ ≡ 6 (mod 8)` at `ρ ≈ 1.06`, where only the short-window row (1,1,1) fits. It needs 8 lifts and has room
  for one.
- Brady: the same arithmetic task (force the quotient mod 4) is done by 16 lifts inside a window of `83³`. That
  requires a non-regular form and a representation theorem far beyond Legendre.

**What would repair it.** A row with a proved criterion and window `m³ ≳ (4/3)(8·2ˢ)³/2ˢ`-relative size. That
means coefficients of order 10 or more with gcd 1, and no such regular ternary form exists. Alternatively, a
Brady-type theorem, whose threshold (about `e^{10⁷}` for octahedral numbers) is far beyond every finite range below.

## 5. Audit of the overlap (`audit.py`, `audit.txt`)

From `U = 470 000 000 000 000 000 000` (Lin et al., IWOCA 2024, five terms through `4.71·10²⁰` [paper, published
computation]): take the largest `j` with `j(j+1)/2 ≤ U + 1`, then `U ← U + Q(j+1)`.

| terms | endpoint | `j` |
| --- | --- | --- |
| six | 4 803 309 045 282 974 561 891 569 969 845 | 30 659 419 433 |
| seven | 4 962 545 917 459 763 548 345 479 408 217 967 022 324 565 755 | 3 099 454 482 738 203 |

Both match the expected values exactly. They rely on the published finite computation and are **not**
kernel-certified.

- **Kernel-checked range:** `seven_upto` gives `n ≤ 27 548 634 627 361 340 462` (about `2.75·10¹⁹`), via the
  repository's `five_upto` / `six_upto` / `seven_upto` chain.
- **Table threshold:** none, since the table is incomplete. Even a Brady-type tail (about `e^{10⁷}`) would not meet
  the paper-level endpoint `4.96·10⁴⁵ ≈ e^{105}`.
- **What is still missing:** for a paper-level all-n seven, a tail argument starting at or below `4.96·10⁴⁵ + 1`.
  For a fully Lean-checked one, a tail starting at or below `2.75·10¹⁹ + 1`, plus Legendre in Lean if Legendre-type
  rows are used.

## Files

- `research/sevens/table/`:
  - `rows.py`: rows and criteria.
  - `cover.py`, `cover2.py`: the cell checker.
  - `geomap.py`.
  - `holefind.py` (output `interior_hole.txt`).
  - `witness.py` (`witness_k30.txt`, `witness_family.txt`).
  - `validate.py` (`validate.txt`).
  - `audit.py` (`audit.txt`).
  - `cover_K1_N5_I2_d6.txt`.
- `lean/Proofs/Template.lean`, imported in `Proofs.lean`.
