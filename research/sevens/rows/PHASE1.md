# Phase 1 (elementary unconditional route): outcome — killed

The question was whether elementary six-term rules can close `∀ n` when combined with a selector. That means
rules proved from Legendre, Gauss Eureka or `G_rep` by identities and congruence fixes, possibly with
half-integer centres. The answer is no in this design space, for two quantitative reasons that must hold at once.

## Geometry (selection)

Let the rule scale be `G` and the selector modulus `S = σG`, so `G | N` is forced and `N mod S` can be targeted.
Let the rule window be `[A, A+w]·G³`.

- **Dyadic selector.** Candidates are spaced `2S` apart and the first may have `Q(k₀) < (4/3)σ³G³`. A jump at
  index `K` is about `S·K²`. The band of `n` covered with certainty is
  `[A + (4/3)σ³, A + w + (w/σ)^{3/2}/6]·G³`.
  - Tiling `G ↦ 2G` needs a ratio of at least 8.
  - For a balanced form with coefficients about `c` (`A ≈ c³`, `w ≈ c³`), this forces `c^{3/2} ≳ 42σ^{3/2}`,
    i.e. **`c ≳ 12σ`**.
- **`{2,3}`-smooth or odd-scale selector** (`F_b`, period `6S`). The first candidate can reach `36σ³G³`, so the
  requirement is stronger still.
- Examples:
  - `(4,5,6)` with its complete class `m ≡ 10 mod 16`: `σ = 16`, band `[5596, 200]`, which is empty.
  - The triangular equal-centre rule, complete with `σ = 1` but needing an odd scale: band `[36.1, 0.25]`, empty.

## Local completeness

A ternary form is anisotropic at some finite prime, by Hilbert reciprocity. So completeness on a window needs
either a forced residue class, which raises `σ`, or linked complementary partners. The only linked complete
windows found cover 3.8% of the log-octave (REPORT7). Every rule with an elementary proof has coefficients
at most about 6 relative to its scale. Large-coefficient forms that are numerically complete are not regular
and need Duke–Schulze-Pillot or Linnik, which are ineffective or give astronomically large thresholds
(Brady: about `e^{10^7}`).

## Divisor reformulation

Allowing any odd `G` (half-integer centres plus Gauss) reduces `∀ n` to: some value `n − Q(k)` with
`k ≤ 0.91G` has an odd divisor `G` coprime to 6 in `[(4n)^{1/3}, (1+δ)(4n)^{1/3}]`. Equivalently, the cubic
`x³ − x − 6n` has a root modulo some such `G` in the right range. This is a divisors-in-short-intervals
problem for cubic-polynomial values, uniform in the constant term `n`. It is known only on average.

## What would unlock it (new theorems, not engineering)

- An effective, unconditional box-cap or equidistribution theorem for representations by a fixed ternary
  form. The smallest case is `OddCap`. It is blocked by Siegel zeros; Tatuzawa allows one exception, as in
  Brady's "one of `m`, `m′`" trick, but the constants are huge.
- Or an unconditional "every `n` has `k` with `n − Q(k)` having a divisor in the window" theorem.

Proved in Lean and unchanged by this kill: `seven_upto_B`, `six_window_123`, `six_window_even`,
`seven_of_rowHyp`, and `seven_of_rows : RowsLow → OddCap → ∀ n`.
