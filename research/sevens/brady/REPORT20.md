# Brady's theorem specialized to tetrahedral numbers: three pieces and the binding bound

Source: Z. Brady, *Sums of seven octahedral numbers*, arXiv:1509.04316v2 (J. London Math. Soc. 93 (2016)). It was
read in full from the arXiv PDF; line references are to the extracted text.

Labels:
- **[Lean]**: kernel-checked; axioms [propext, Classical.choice, Quot.sound] only; no `sorry`, `admit` or
  `native_decide`.
- **[comp]**: exact computation.
- **[paper]**: Brady's published statements, not re-verified here.
- **[proof]**: an argument given here.

No "sufficiently large" is counted as overlap below.

## 0. Theorem 2 specialized literally, and why the explicit route is the Theorem 3 pattern

`Q(x) = (x³ − x)/6` is `f = a(x³ − x)/6 + b(x² − x)/2 + cx` with `(a, b, c) = (1, 0, 0)`.

- **Hypotheses hold.** By Lemma 2, `Q` is surjective on `ℤ₂` and on `ℤ₃` (the valuation of `gcd(a/6, b/2) = 1/6` is
  nonzero at 2 and 3), and `v_p(a) = 0 ≤ v_p(2b) = ∞`.
- **Theorem 2's construction for `Q`.** With `p = 2`, `g = gcd(a, 2b) = 1`, `a′ = a″ = 1` and `b′ = b″ = 0`, the pair
  centres are `αqʲ/2` with `q` a power of 2 and `x, y, z` even. This is exactly our template construction (REPORT17)
  at a dyadic scale.
- **Its forms are not explicit.** The triples `(α, β, γ)` come from Lemma 5: products of powers of six primes,
  pinned to scale `D` via Lemma 3 with an unspecified `D₀`. Lemma 4's representation constant is only "effectively
  computable". This route yields no explicit cutoff.
- **The explicit route.** `Q` is surjective at both 2 and 3, which is the octahedral situation. So Brady's
  Theorem 3 shortcut applies: scales `T = 2ᵃ3ᵇ`, which are dense on the log scale, a **single** form
  `83x² + 91y² + 99z²`, and his explicit Theorem 4. Pieces 1–3 below follow that pattern.

## 1. Piece 1: coefficient triple and size interval [comp + Lean]

- **Identity:** `Q(83T ± x)`, `Q(91T ± y)`, `Q(99T ± z)` give
  `n = Q(u) + C(T) + T(83x² + 91y² + 99z²)` with `C(T) = 765219T³ − 91T`. This is `brady_constant` [Lean]; here
  `A = 83³ + 91³ + 99³ = 2295657 = 3·765219` and `B = 273`.
- **Box:** `m < 83³T² = 571787T²` gives `|x| ≤ 83T`, `|y| ≤ 91T`, `|z| ≤ 99T`. With this,
  **`seven_of_brady_form`** [Lean] gives seven terms from any representation `m = 83x² + 91y² + 99z²`.
- **Size window, exact.** Take `T ∈ [(n/1336000)^{1/3}, (n/1054000)^{1/3}]` and `u < 120T` (so
  `Q(u) < 288000T³`). Then:
  - `n − C − Q(u) ≤ 1336000T³ − 765219T³ + 91T < 571787T³`, so `m < 83³T²`;
  - `n − C − Q(u) ≥ (1054000 − 765219 − 288000)T³ + 111T > 781T³`, so `m > 781T²`.
- **Existence of a scale `T = 2ᵃ3ᵇ` in an allowed class mod 5** (`window_max.py`, exact enumeration of
  `a·log 2 + b·log 3`). The window has log-width `log(1336000/1054000)/3 = 0.07903`. Every window contains an
  admissible `T` once `log T > 23.82`, which is the worst case, `n ≡ 2 (mod 5)`. So **pieces 1–2 are uniform for
  `log n > 85.55`**.
- For comparison: Brady's own step `2^{−336}3^{212} ≈ 1.0084 ≡ 1 (mod 5)` needs exponents of order `10⁵`, so it
  only works for astronomically large `n`. The direct enumeration replaces it.

## 2. Piece 2: singleton congruences and the squarefree-part distinction [comp + proof]

- **`T mod 5`.** `Q mod 5` takes the values `{0, 1, 4}`, and `C ≡ −T³ − T (mod 5)`. For each `n mod 5` there is an
  admissible `T mod 5` (all classes for `n ≡ 0, 1, 4`; `{1, 2, 3}` for `n ≡ 2`; `{2, 3, 4}` for `n ≡ 3`) and a value
  `q ∈ {0, 1, 4}` with `m ≡ T⁻¹(n − C − q) ∈ {2, 3} (mod 5)`. The full table is in `brady_Q.txt`.
- **`u mod 4T`.** `t ↦ Q(6t)` is a bijection modulo any `{2,3}`-smooth modulus (`exists_tet_six_mod_of`,
  `Uniform/SixScales.lean` [Lean]). Choose `t₀ mod 4T` with `Q(6t₀) ≡ n − C − 3T (mod 4T)`; then `T ∣ n − C − Q(u)`
  and `m ≡ 3 (mod 4)`.
- **`u mod 5`.** Write `u = 6(t₀ + 4Tk)`, `k ∈ {0, …, 4}`. Since `24T` is invertible mod 5, `u mod 5` runs over all
  classes, so `Q(u) ≡ q (mod 5)` is reachable. Then `u < 120T`.
- **Second singleton.** Take `u′` the same way with `Q(6t₁) ≡ n − C − 2T (mod 4T)` and the same `q`. Then
  `m′ ≡ 2 (mod 4)` and `m′ ≡ m (mod 5)`.
- **Different squarefree parts.** `r = 83·91·99 = 747747 ≡ 3 (mod 4)`, so `rm ≡ 1 (mod 4)` (odd squarefree part)
  while `rm′ ≡ 2 (mod 4)` (even squarefree part). This is Brady's "rm and rm′ must have different squarefree parts".
- **Regression [comp].** Four end-to-end examples with `T ∈ {162, 256, 324}` (`m` in Brady's computer-verified range
  `(689469562, 10¹⁰)`) give exact seven-term representations, e.g.

  `38216848170655 = Q(6366) + Q(27007) + Q(26777) + Q(40820) + Q(18148) + Q(48218) + Q(15934)`.

## 3. Piece 3: the effective ternary bound, and the first inequality that blocks overlap

**Statement used [paper, Theorem 4].** If `m, m′ > e^{6.6·10⁶}`, `m, m′ ≡ ±2 (mod 5)`, `m ≡ 3 (mod 4)` and
`m′ ≡ 2 (mod 4)`, then one of `m, m′` is primitively represented by `83x² + 91y² + 99z²`.

**Where `6.6·10⁶` comes from** (`piece3.py`, from the constants stated in Lemmas 8, 10 and 17):
1. **Tourist count (first inequality in the proof):** `5·8127360·(rm)^{1/2 − 1/165200} < t(rm)/3`, with the
   Siegel–Tatuzawa-type lower bound (Lemma 10, `ε = 10⁻⁶`) `t(rm) > 12(rm)^{1/2 − 10⁻⁶}/(9·10⁶π)`. This needs
   `(rm)^{5.0533·10⁻⁶} > e^{33.29}`, i.e. **`log(rm) > 6.588·10⁶`**. (The exponent claim
   `(11421/11422)(1/2 + 1/26510) < 1/2 − 1/165200` checks exactly.)
2. **Divisor sum:** `e⁷⁵(rm)^{1/2 + 1/46635 + 10⁻⁶ − τ} ≤ t(rm)/96` with `τ = 1/26510` needs
   `(rm)^{1.4278·10⁻⁵} > e^{94.24}`, i.e. `log(rm) > 6.600·10⁶`. Absorbing `log(rm)⁹ ≤ (rm)^{1/46635}` is also tight
   there: 141.3 against 141.5.

**What overlap needs.** With the widest window, `m > 781T²` and `T ≥ (n/1336000)^{1/3}`. At
`n = N* = 4962545917459763548345479408217967022324565755 + 1` (`log N* = 105.22`), this gives `log T ≥ 30.37` and
**`log m ≥ 67.40`**. So all-n seven at paper level, through this construction, needs:

> **Needed:** Theorem 4 (same form and congruences) valid for `m, m′ > e^{67.4} ≈ 1.9·10²⁹`.
>
> **Best justified:** `m, m′ > e^{6.6·10⁶}` (Brady, published). Through pieces 1–2 this gives seven tetrahedral
> numbers for every `n > e^{9.9·10⁶}`, roughly: `m > 781T²` and `T ≥ (n/1336000)^{1/3}`.

**First failing inequality.** The tourist count, inequality 1. At `log(rm) = 67.4 + log 747747 = 80.9`, its left
side exceeds the right by a factor of about `e^{33.3 − 0.0004}`. Closing it at that size would need a saving exponent
of about `0.41` in place of `5.05·10⁻⁶`. Two notes on that exponent:
- Its main part `1/11422` is the decay rate of non-backtracking walks avoiding the 192 good vertices among 1 354 752.
  That rate is essentially the good-vertex density divided by `ln 5` (`8.81·10⁻⁵` against `8.76·10⁻⁵`), so Brady's
  Lemma 8 is already near the best that graph allows. [comp; the density comparison is a heuristic, not a theorem]
- Even with `ε → 0` in Lemma 10, the gap is at most about `1/(2·11422)`. That would need `log(rm) ≳ 7·10⁵`, still far
  above 81.

So **within Linnik–Malyšev–Brady's method the cutoff cannot be brought near `e^{105}`**. Brady's Remark 3 also gives a
non-represented value, `689469562`, with conditions checked only up to `10¹⁰`.

## 4. Status

- **Pieces 1–2 [Lean + comp]:** explicit, uniform for `log n > 85.55`. `seven_of_brady_form` and `brady_constant`
  are proved in Lean; the bijectivity of `Q(6t)` mod `2ᵃ3ᵇ` is already in the repository.
- **Piece 3 [paper]:** Brady's bound `e^{6.6·10⁶}` on `m`, i.e. about `e^{9.9·10⁶}` on `n`. That does not overlap
  `4.9625·10⁴⁵` (paper-level finite range, via Lin et al.) or Lean's `seven_upto` (`2.75·10¹⁹`). The bound we would
  need is `e^{67.4}` on `m`.
- No all-n claim. A kernel-checked version would additionally need Theorem 4 and the three-square theorem in Lean,
  plus a certificate for the finite range.

## Files

- `research/sevens/brady/`: `brady_Q.py`, `piece3.py`, `window_max.py`, and their `.txt` outputs.
- `lean/Proofs/BradyForm.lean`, imported in `Proofs.lean`.
