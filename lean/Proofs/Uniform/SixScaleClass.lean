import Proofs.Uniform.SixScales
import Proofs.Uniform.CheckRules

/-!
# A uniform residue-class lemma for the SixScales target

`SixScale D`: every `r = D·s` with `375D²/2 ≤ s ≤ 375D²` is a sum of at most six tetrahedral numbers.
For every even `D` (all five SixScales families `c·2^a`, `a ≥ 1`), centres `6D,6D,6D` (rule A111 at `H = 6D`):
`D·s = 6·tet(6D) + 6D·m` with `m = s/6 + 1 − 36D²`.  If `6 ∣ s`, `s/6 mod 8 ∈ {0,1,2,4,5}` and
`216D² ≤ s + 6 ≤ 432D²`, then `m ≡ s/6 + 1 (mod 8) ∈ {1,2,3,5,6}` is never `4^e(8l+7)`, and `m ≤ 36D²`.
-/

namespace Tetrahedral

open Simplex

lemma notExc_of_mod8_set (N : ℕ) (h : N % 8 = 1 ∨ N % 8 = 2 ∨ N % 8 = 3 ∨ N % 8 = 5 ∨ N % 8 = 6) :
    ∀ e l : ℕ, N ≠ 4 ^ e * (8 * l + 7) := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · have : 4 ∣ N := ⟨4 ^ e * (8 * l + 7), by rw [he]; ring⟩
    omega

/-- **Uniform class lemma** (any even `D`). -/
theorem six_class111 (D s : ℕ) (hD : 2 ∣ D) (h6 : 6 ∣ s)
    (h8 : s / 6 % 8 = 0 ∨ s / 6 % 8 = 1 ∨ s / 6 % 8 = 2 ∨ s / 6 % 8 = 4 ∨ s / 6 % 8 = 5)
    (hlo : 216 * D ^ 2 ≤ s + 6) (hhi : s + 6 ≤ 432 * D ^ 2) : SumOfAtMost 3 6 (D * s) := by
  obtain ⟨d, rfl⟩ := hD
  obtain ⟨u, rfl⟩ := h6
  have hu : 6 * u / 6 = u := by omega
  rw [hu] at h8
  set Q := d ^ 2 with hQ
  have e2 : (2 * d) ^ 2 = 4 * Q := by rw [hQ]; ring
  rw [e2] at hlo hhi
  set m := u + 1 - 144 * Q with hm
  have hm8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
  refine six_of_divisor (2 * d * (6 * u)) (6 * (2 * d)) m ?_ (notExc_of_mod8_set m hm8) ?_
  · have : (6 * (2 * d)) ^ 2 = 144 * Q := by rw [hQ]; ring
    rw [this]; omega
  · have h6t := six_mul_tet_int (6 * (2 * d))
    have hmz : (m : ℤ) = u + 1 - 144 * d ^ 2 := by
      have : 144 * Q ≤ u + 1 := by omega
      rw [hm]; push_cast [this]; rw [hQ]; push_cast; ring
    have : ((2 * d * (6 * u) : ℕ) : ℤ) = 6 * tet (6 * (2 * d)) + (6 * (2 * d) : ℕ) * m := by
      push_cast at h6t ⊢; rw [hmz, h6t]; ring
    exact_mod_cast this

/-- The class lemma in SixScale form: `r = D·s`, the SixScale band intersected with `216D² ≤ s + 6`. -/
theorem sixScale_class111 (D r : ℕ) (hD : 2 ∣ D) (hr : D ∣ r) (hDpos : 0 < D)
    (h6 : 6 ∣ r / D) (h8 : r / D / 6 % 8 = 0 ∨ r / D / 6 % 8 = 1 ∨ r / D / 6 % 8 = 2 ∨ r / D / 6 % 8 = 4 ∨
      r / D / 6 % 8 = 5)
    (hlo : 216 * D ^ 2 ≤ r / D + 6) (hhi : r ≤ 375 * D ^ 3) : SumOfAtMost 3 6 r := by
  obtain ⟨s, rfl⟩ := hr
  have hs : D * s / D = s := Nat.mul_div_cancel_left s hDpos
  rw [hs] at h6 h8 hlo
  refine six_class111 D s hD h6 h8 hlo ?_
  have : D * s ≤ D * (375 * D ^ 2) := by rw [show D * (375 * D ^ 2) = 375 * D ^ 3 by ring]; exact hhi
  have := Nat.le_of_mul_le_mul_left this hDpos
  nlinarith [sq_nonneg D, Nat.one_le_iff_ne_zero.mpr hDpos.ne', Nat.mul_le_mul hDpos hDpos]

/-- **Exact form** (any even `D`): `6 ∣ s`, `216D² ≤ s + 6 ≤ 432D²` and `m' = s/6 + 1 − 36D²` not of the form
`4^e(8l+7)` (`m' = 0` allowed) ⇒ `D·s` is a sum of at most six tetrahedral numbers. -/
theorem six_class111_exact (D s : ℕ) (hD : 2 ∣ D) (h6 : 6 ∣ s) (hlo : 216 * D ^ 2 ≤ s + 6) (hhi : s + 6 ≤ 432 * D ^ 2)
    (hne : NotExc (s / 6 + 1 - 36 * D ^ 2)) : SumOfAtMost 3 6 (D * s) := by
  obtain ⟨d, rfl⟩ := hD
  obtain ⟨u, rfl⟩ := h6
  have hu : 6 * u / 6 = u := by omega
  rw [hu] at hne
  set Q := d ^ 2 with hQ
  have e2 : (2 * d) ^ 2 = 4 * Q := by rw [hQ]; ring
  rw [e2] at hlo hhi hne
  refine six_of_divisor (2 * d * (6 * u)) (6 * (2 * d)) (u + 1 - 36 * (4 * Q)) ?_ hne ?_
  · have : (6 * (2 * d)) ^ 2 = 144 * Q := by rw [hQ]; ring
    rw [this]; omega
  · have h6t := six_mul_tet_int (6 * (2 * d))
    have hmz : ((u + 1 - 36 * (4 * Q) : ℕ) : ℤ) = u + 1 - 144 * d ^ 2 := by
      have : 36 * (4 * Q) ≤ u + 1 := by omega
      push_cast [this]; rw [hQ]; push_cast; ring
    have : ((2 * d * (6 * u) : ℕ) : ℤ) = 6 * tet (6 * (2 * d)) + (6 * (2 * d) : ℕ) * (u + 1 - 36 * (4 * Q) : ℕ) := by
      rw [hmz]; push_cast at h6t ⊢; rw [h6t]; ring
    exact_mod_cast this

end Tetrahedral

#print axioms Tetrahedral.six_class111
#print axioms Tetrahedral.sixScale_class111
#print axioms Tetrahedral.six_class111_exact
