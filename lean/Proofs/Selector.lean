import Proofs.ScaleObstruction

/-!
# The one-row selector: window uniqueness and the ternary tie

`Q(x) = (x³ − x)/6`. One-row template at scale `g`:
`n = Q(r) + Σⱼ [Q(g + xⱼ) + Q(g − xⱼ)] = Q(r) + (g³ − g) + g·(x₁² + x₂² + x₃²)`.

* **`window_unique`:** for `r ≥ 0` and `g ≥ 2`, `Q(r + 2g) − Q(r) > g³`. The box window
  `n − 2g³ + g ≤ Q(r) ≤ n − g³ + g` has width `g³`, so it holds at most one member of any progression of step
  `≥ 2g`.
* **`window_unique'`:** the same for any step `L ≥ 2g` (monotonicity of `Q` on `r ≥ 0`).
* **`ternary_tie`:** if `r₁, r₂, r₃` are roots of `x³ − x ≡ c (mod 3ᵐ)` and pairwise differences are units mod 3,
  then `r₁ + r₂ + r₃ ≡ 0 (mod 3ᵐ)` (no `x²` term). The three branch roots of the selector are tied.
-/

namespace Weyl

theorem window_unique (r g : ℤ) (hr : 0 ≤ r) (hg : 2 ≤ g) : Q (r + 2 * g) - Q r > g ^ 3 := by
  have h1 := six_Q (r + 2 * g); have h2 := six_Q r
  have key : 6 * (Q (r + 2 * g) - Q r) = 2 * g * (3 * r ^ 2 + 6 * r * g + 4 * g ^ 2 - 1) := by
    linear_combination h1 - h2
  have hpos : 2 * g * (3 * r ^ 2 + 6 * r * g + 4 * g ^ 2 - 1) > 6 * g ^ 3 := by
    have : 0 ≤ 3 * r ^ 2 + 6 * r * g := by positivity
    nlinarith
  linarith

lemma Q_mono (x y : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) : Q x ≤ Q y := by
  have h1 := six_Q x; have h2 := six_Q y
  have : 6 * (Q y - Q x) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by linear_combination h2 - h1
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; rfl
  · have hy : 1 ≤ y := by omega
    have : 0 ≤ (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by
      apply mul_nonneg (by linarith); nlinarith
    linarith

theorem window_unique' (r g L : ℤ) (hr : 0 ≤ r) (hg : 2 ≤ g) (hL : 2 * g ≤ L) : Q (r + L) - Q r > g ^ 3 := by
  have := window_unique r g hr hg
  have := Q_mono (r + 2 * g) (r + L) (by linarith) (by linarith)
  linarith

theorem ternary_tie (m : ℕ) (c r₁ r₂ r₃ : ℤ)
    (h₁ : (3 : ℤ) ^ m ∣ r₁ ^ 3 - r₁ - c) (h₂ : (3 : ℤ) ^ m ∣ r₂ ^ 3 - r₂ - c) (h₃ : (3 : ℤ) ^ m ∣ r₃ ^ 3 - r₃ - c)
    (u₁₂ : IsCoprime (r₁ - r₂) 3) (u₂₃ : IsCoprime (r₂ - r₃) 3) (u₁₃ : IsCoprime (r₁ - r₃) 3) :
    (3 : ℤ) ^ m ∣ r₁ + r₂ + r₃ := by
  have e12 : (3 : ℤ) ^ m ∣ r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 1 := by
    have : (3 : ℤ) ^ m ∣ (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 1) := by
      have := dvd_sub h₁ h₂; convert this using 1; ring
    exact (IsCoprime.pow_right u₁₂).symm.dvd_of_dvd_mul_left this
  have e23 : (3 : ℤ) ^ m ∣ r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 - 1 := by
    have : (3 : ℤ) ^ m ∣ (r₂ - r₃) * (r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 - 1) := by
      have := dvd_sub h₂ h₃; convert this using 1; ring
    exact (IsCoprime.pow_right u₂₃).symm.dvd_of_dvd_mul_left this
  have : (3 : ℤ) ^ m ∣ (r₁ - r₃) * (r₁ + r₂ + r₃) := by
    have := dvd_sub e12 e23; convert this using 1; ring
  exact (IsCoprime.pow_right u₁₃).symm.dvd_of_dvd_mul_left this

end Weyl
