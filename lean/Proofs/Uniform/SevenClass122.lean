import Proofs.Uniform.SixScaleClass122

/-!
# Original integers: the (1,2,2)-at-`3D` class

`D = 2^i·3^j` (`i ≥ 1`), `189D³ ≤ n`, `n + 5D ≤ 207D³`.  With `t < D`, `tet(6t) ≡ n (mod D)` (unique) and `s = (n − tet(6t))/D`
(so `153D² ≤ s ≤ 207D²`): if `s ≡ 1 (mod 3)` and `m = (s+5)/3 − 51D²` satisfies `m ≡ 2 (mod 24)`, or
`m ≡ 0, 3 (mod 4)` with `m` not `4^e(8l+7)`, then `n` is a sum of at most seven tetrahedral numbers.
-/

namespace Tetrahedral

open Simplex

theorem seven_class122 (i j n : ℕ) (hi : 1 ≤ i) (h1 : 189 * (2 ^ i * 3 ^ j) ^ 3 ≤ n)
    (h2 : n + 5 * (2 ^ i * 3 ^ j) ≤ 207 * (2 ^ i * 3 ^ j) ^ 3)
    (hcls : ∀ t, t < 2 ^ i * 3 ^ j → tet (6 * t) % (2 ^ i * 3 ^ j) = n % (2 ^ i * 3 ^ j) →
      (n - tet (6 * t)) / (2 ^ i * 3 ^ j) % 3 = 1 ∧
      let m := ((n - tet (6 * t)) / (2 ^ i * 3 ^ j) + 5) / 3 - 51 * (2 ^ i * 3 ^ j) ^ 2
      (m % 24 = 2 ∨ ((m % 4 = 0 ∨ m % 4 = 3) ∧ NotExc m))) :
    SumOfAtMost 3 7 n := by
  set D := 2 ^ i * 3 ^ j with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨t, ht, hmod⟩ := exists_tet_six_mod i j n
  rw [← hD] at ht hmod
  have hlt := tet_six_lt t D ht
  have hdvd : D ∣ n - tet (6 * t) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
  obtain ⟨s, hs⟩ := hdvd
  have hsD : (n - tet (6 * t)) / D = s := by rw [hs, Nat.mul_div_cancel_left _ hD0]
  obtain ⟨h3, hc⟩ := hcls t ht hmod
  rw [hsD] at h3 hc
  have hP : 0 < D ^ 3 := by positivity
  -- 153 D² ≤ s ≤ 207 D²
  have hlo : 153 * D ^ 2 ≤ s + 5 := by
    have : D * (153 * D ^ 2) ≤ D * s := by
      rw [← hs]; have : D * (153 * D ^ 2) = 153 * D ^ 3 := by ring
      omega
    have := Nat.le_of_mul_le_mul_left this hD0; omega
  have hhi : s + 5 ≤ 207 * D ^ 2 := by
    have : D * (s + 5) ≤ D * (207 * D ^ 2) := by
      have e1 : D * (207 * D ^ 2) = 207 * D ^ 3 := by ring
      have e2 : D * (s + 5) = D * s + 5 * D := by ring
      rw [e1, e2, ← hs]; omega
    exact Nat.le_of_mul_le_mul_left this hD0
  have hsix : SumOfAtMost 3 6 (D * s) := by
    apply six_class122 D s h3 hlo
    set m := (s + 5) / 3 - 51 * D ^ 2 with hm
    have hs3 : s + 5 ≤ 207 * D ^ 2 := hhi
    rcases hc with h24 | ⟨h4, hne⟩
    · exact Or.inr ⟨h24, hs3⟩
    · exact Or.inl ⟨h4, hne, by omega⟩
  have := seven_of_six_add _ (6 * t) (by rw [← hs] at hsix; exact hsix)
  rwa [show tet (6 * t) + (n - tet (6 * t)) = n by omega] at this

end Tetrahedral

#print axioms Tetrahedral.seven_class122
