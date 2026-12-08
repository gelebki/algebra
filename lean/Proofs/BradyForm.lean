import Proofs.BoundedRep

/-!
# Brady's single form for tetrahedral numbers: the size reduction

Specializing Brady's construction (arXiv:1509.04316, Theorem 3 pattern) to `Q(x) = (x³ − x)/6` with the template
`(83, 91, 99)`:

  `n = Q(u) + 2Q(83T) + 2Q(91T) + 2Q(99T) + T·m`,  `2Q(83T) + 2Q(91T) + 2Q(99T) = 765219T³ − 91T`.

* **`seven_of_brady_form`:** if `n = Q(u) + T·R`, `3R = 2295657T² − 273 + 3m`, `m = 83x² + 91y² + 99z²` and
  `m < 571787T² = 83³T²`, then `n` is a sum of at most seven tetrahedral numbers, with indices `u`, `83T ± x`,
  `91T ± y`, `99T ± z`.

The representation of `m` by `83x² + 91y² + 99z²` is a hypothesis. Brady's Theorem 4 [paper] supplies it for
`m, m′ > e^{6.6·10⁶}` under his congruence conditions; no such statement is proved here.
-/

namespace Weyl

open Simplex

theorem seven_of_brady_form (n u T : ℕ) (R m x y z : ℤ) (hn : (n : ℤ) = Q u + T * R)
    (hR : 3 * R = 2295657 * (T : ℤ) ^ 2 - 273 + 3 * m) (hrep : m = 83 * x ^ 2 + 91 * y ^ 2 + 99 * z ^ 2)
    (hm : m < 571787 * (T : ℤ) ^ 2) : SumOfAtMost 3 7 n := by
  have hT : (0 : ℤ) ≤ T := by positivity
  have bx : x ^ 2 ≤ (83 * (T : ℤ)) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have by' : y ^ 2 ≤ (91 * (T : ℤ)) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg (T : ℤ)]
  have bz : z ^ 2 ≤ (99 * (T : ℤ)) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (T : ℤ)]
  refine seven_of_template_box n u T 83 91 99 R m x y z hn (by rw [hR]; push_cast; ring) (by rw [hrep]; push_cast; ring)
    (abs_le_of_sq_le (by positivity) (by push_cast; exact bx))
    (abs_le_of_sq_le (by positivity) (by push_cast; exact by'))
    (abs_le_of_sq_le (by positivity) (by push_cast; exact bz))

/-- The constant of the construction. -/
lemma brady_constant (T : ℤ) : 2 * Q (83 * T) + 2 * Q (91 * T) + 2 * Q (99 * T) = 765219 * T ^ 3 - 91 * T := by
  have h1 := six_Q (83 * T); have h2 := six_Q (91 * T); have h3 := six_Q (99 * T)
  have : 6 * (2 * Q (83 * T) + 2 * Q (91 * T) + 2 * Q (99 * T)) = 6 * (765219 * T ^ 3 - 91 * T) := by
    linear_combination 2 * h1 + 2 * h2 + 2 * h3
  linarith

end Weyl
