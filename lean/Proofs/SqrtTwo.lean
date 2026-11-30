import Mathlib

/-!
# √2 is irrational

Proved from basic facts (parity, strong induction, fractions), without using
Mathlib's own `irrational_sqrt_two`.

Plan:
1. Whole-number core (infinite descent): if `a² = 2·b²` then `a = 0`.
   Both `a` and `b` must be even, and halving them gives a smaller solution.
2. If `√2 = q` for a rational `q = num/den`, then `num² = 2·den²`,
   so `num = 0` by step 1, so `q = 0`, but `0² ≠ 2`.
-/

namespace SqrtTwo

/-- Infinite descent: the only solution of `a² = 2·b²` in natural numbers has `a = 0`. -/
theorem eq_zero_of_sq_eq_two_mul_sq (a : ℕ) : ∀ b : ℕ, a ^ 2 = 2 * b ^ 2 → a = 0 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b h
  -- a² = b² + b² is even, so a is even: a = c + c.
  have ha : Even a := (Nat.even_pow.mp ⟨b ^ 2, by rw [h]; ring⟩).1
  obtain ⟨c, rfl⟩ := ha
  -- (2c)² = 2b² gives b² = 2c², so b is even too: b = d + d.
  have h2 : b ^ 2 = 2 * c ^ 2 := by nlinarith [h]
  have hb : Even b := (Nat.even_pow.mp ⟨c ^ 2, by rw [h2]; ring⟩).1
  obtain ⟨d, rfl⟩ := hb
  -- (2d)² = 2c² gives c² = 2d²: a new solution (c, d) with c smaller than a = 2c.
  have h3 : c ^ 2 = 2 * d ^ 2 := by nlinarith [h2]
  rcases Nat.eq_zero_or_pos c with hc | hc
  · omega
  · -- c < 2c, so the induction hypothesis applies to c and forces c = 0: contradiction.
    have := ih c (by omega) d h3
    omega

/-- √2 is irrational: it is not equal to any rational number. -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  -- Suppose √2 = q for some rational q.
  rintro ⟨q, hq⟩
  -- Then q² = 2.
  have h2 : (q : ℝ) ^ 2 = 2 := by rw [hq]; exact Real.sq_sqrt (by norm_num)
  have hq2 : q ^ 2 = 2 := by exact_mod_cast h2
  -- Write q = num / den (den > 0); clearing denominators gives num² = 2·den².
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have key : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q] at hq2
    field_simp at hq2
    linarith
  have keyZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast key
  -- Pass to natural numbers via |num|.
  have keyN : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs keyZ
  -- Infinite descent: |num| = 0, so num = 0, so q = 0.
  have hnum : q.num = 0 := Int.natAbs_eq_zero.mp (eq_zero_of_sq_eq_two_mul_sq _ _ keyN)
  have hq0 : q = 0 := Rat.num_eq_zero.mp hnum
  -- But 0² = 0 ≠ 2. Contradiction.
  rw [hq0] at hq2
  norm_num at hq2

end SqrtTwo

-- Check that nothing was faked: should list only propext, Classical.choice, Quot.sound.
#print axioms SqrtTwo.sqrt_two_irrational
