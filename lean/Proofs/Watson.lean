import Proofs.Tetrahedral

/-!
# Watson (1952): every positive integer is a sum of eight tetrahedral numbers

G. L. Watson, *Sums of eight values of a cubic polynomial*, J. London Math. Soc. 27 (1952).
With `P(x) = tet x = (x³ − x)/6`:

* **Lemma 3 (core, this file so far).** If `m` is odd, `m ∣ N` and `m³/8 < N < m³/4`, then `N` is
  a sum of six tetrahedral numbers. Pairing around the half-integer centre `m/2`:
  `48·(tet((m+u)/2) + tet((m−u)/2)) = 2m³ − 8m + 6mu²`, and the three-square theorem for
  `8k + 3` supplies `u, v, w`.
-/

namespace Tetrahedral

open Simplex

/-- `48·tet U = (2U)³ − 4·(2U)`. -/
lemma fortyeight_tet (U : ℕ) : 48 * (tet U : ℤ) = (2 * U : ℤ) ^ 3 - 4 * (2 * U) := by
  have h := six_mul_tet_int U
  linear_combination 8 * h

/-- **Half-centre pairing.** For odd `m`, odd `u ≤ m`:
`48·(tet((m+u)/2) + tet((m−u)/2)) = 2m³ − 8m + 6m·u²`. -/
lemma half_pair (m u : ℕ) (hm : m % 2 = 1) (hu : u % 2 = 1) (hum : u ≤ m) :
    48 * ((tet ((m + u) / 2) : ℤ) + tet ((m - u) / 2)) = 2 * (m : ℤ) ^ 3 - 8 * m + 6 * m * u ^ 2 := by
  have h1 := fortyeight_tet ((m + u) / 2)
  have h2 := fortyeight_tet ((m - u) / 2)
  have e1 : (2 * ((m + u) / 2) : ℕ) = m + u := by omega
  have e2 : (2 * ((m - u) / 2) : ℕ) = m - u := by omega
  have e1' : (2 * (((m + u) / 2 : ℕ) : ℤ)) = (m : ℤ) + u := by exact_mod_cast e1
  have e2' : (2 * (((m - u) / 2 : ℕ) : ℤ)) = (m : ℤ) - u := by
    have : ((m - u : ℕ) : ℤ) = (m : ℤ) - u := by push_cast [Nat.cast_sub hum]; ring
    rw [← this]; exact_mod_cast e2
  rw [mul_add, h1, h2, e1', e2']
  ring

/-- **Watson's Lemma 3, core.** If `m` is odd, `m ∣ N` and `m³ < 8N`, `4N < m³`, then `N` is a
sum of at most six tetrahedral numbers. -/
theorem watson_six (m N : ℕ) (hm : m % 2 = 1) (hdiv : m ∣ N) (hlo : m ^ 3 < 8 * N)
    (hhi : 4 * N < m ^ 3) : SumOfAtMost 3 6 N := by
  obtain ⟨t, rfl⟩ := hdiv
  have hm2 : m ^ 2 % 8 = 1 := by
    have h := Nat.mod_lt m (show 8 > 0 by norm_num)
    have e : m ^ 2 % 8 = (m % 8) ^ 2 % 8 := Nat.pow_mod m 2 8
    have : m % 8 % 2 = 1 := by omega
    rw [e]
    interval_cases hh : m % 8 <;> simp_all
  have hm0 : 0 < m := by omega
  -- m² < 8t and 4t < m²
  have hA : m ^ 2 < 8 * t := by
    have : m * m ^ 2 < m * (8 * t) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hB : 4 * t < m ^ 2 := by
    have : m * (4 * t) < m * m ^ 2 := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  set S := 8 * t + 4 - m ^ 2 with hS
  have hS3 : S % 8 = 3 := by omega
  have hSle : S ≤ m ^ 2 + 2 := by omega
  obtain ⟨u, v, w, huvw⟩ := ThreeSquares.threeSquares83 (S / 8)
  have hS' : u ^ 2 + v ^ 2 + w ^ 2 = S := by rw [huvw]; omega
  obtain ⟨hu, hv, hw⟩ := GaussEureka.odd_of_sum_eq huvw
  have hle : ∀ z, z ^ 2 ≤ S → z ≤ m := by
    intro z hz
    by_contra h
    push Not at h
    have : (m + 1) ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have hum := hle u (by rw [← hS']; nlinarith [sq_nonneg v, sq_nonneg w])
  have hvm := hle v (by rw [← hS']; nlinarith [sq_nonneg u, sq_nonneg w])
  have hwm := hle w (by rw [← hS']; nlinarith [sq_nonneg u, sq_nonneg v])
  have := sumOfAtMost_of_tets [(m + u) / 2, (m - u) / 2, (m + v) / 2, (m - v) / 2,
    (m + w) / 2, (m - w) / 2] (m * t) ?_
  · simpa using this
  have pu := half_pair m u hm hu hum
  have pv := half_pair m v hm hv hvm
  have pw := half_pair m w hm hw hwm
  have hSz : (S : ℤ) = 8 * t + 4 - (m : ℤ) ^ 2 := by
    rw [hS]; push_cast [show m ^ 2 ≤ 8 * t + 4 by omega]; ring
  have hS'' : (u : ℤ) ^ 2 + v ^ 2 + w ^ 2 = S := by exact_mod_cast hS'
  have key : (48 : ℤ) * ((([(m + u) / 2, (m - u) / 2, (m + v) / 2, (m - v) / 2,
      (m + w) / 2, (m - w) / 2].map tet).sum : ℕ) : ℤ) = 48 * ((m * t : ℕ) : ℤ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linear_combination pu + pv + pw + 6 * (m : ℤ) * hS'' + 6 * (m : ℤ) * hSz
  have := mul_left_cancel₀ (by norm_num : (48 : ℤ) ≠ 0) key
  exact_mod_cast this

end Tetrahedral

#print axioms Tetrahedral.watson_six
