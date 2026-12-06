import Proofs.Uniform.Assembly

/-!
# Splitting `RowHyp` into rows `z mod 32` (`r = P z`, `P = H/16`)

* Row `z ≡ 0 (mod 32)` (`2H ∣ r`) is proved at every exponent: `six_window_even`.
* Row `z ≡ 16 (mod 32)` (`H ∣ r`, `r/H` odd) follows from `OddCap`. Then `m = r/H + 2 − 12H²` is odd and
  `0 ≤ m ≤ 4H²`. A representation `m = x² + 2y² + 3z²` with `4x² ≤ m` (or `m ≤ 2155`) gives
  `|x| ≤ H`, `|y| ≤ 2H`, `|z| ≤ 3H` (`row16_of_oddCap`).
* The remaining rows, `v₂(z) ≤ 3`, are the hypothesis `RowsLow`.

`seven_of_rows : RowsLow → OddCap → ∀ n, SumOfAtMost 3 7 n`.

`OddCap` is the exact missing assertion for row 16. Exhaustive search over all odd `m ≤ 10⁷`
(`research/sevens/rows/capx.py`) finds a representation with `4x² ≤ m` for every odd `m` except
19 values, the largest being 2155. That is evidence, not a proof.
-/

namespace Tetrahedral

open Simplex

/-- Every odd `m` has `m = x² + 2y² + 3z²` with `4x² ≤ m`, or else `m ≤ 2155`. (Open; checked to `10⁷`.) -/
def OddCap : Prop :=
  ∀ m : ℕ, m % 2 = 1 → ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = m ∧ (4 * x ^ 2 ≤ m ∨ m ≤ 2155)

/-- Rows with `v₂(z) ≤ 3`: `P ∣ r` but `H ∤ r`. (Open.) -/
def RowsLow : Prop :=
  ∀ h r : ℕ, 28 ≤ h → 2 ^ (h - 4) ∣ r → ¬ 2 ^ h ∣ r → 12 * (2 ^ h) ^ 3 ≤ r + 2 * 2 ^ h →
    r + 2 * 2 ^ h ≤ 16 * (2 ^ h) ^ 3 → SumOfAtMost 3 6 r

/-- **Row 16 from `OddCap`.** -/
theorem row16_of_oddCap (hcap : OddCap) (h r : ℕ) (hh : 6 ≤ h) (hdiv : 2 ^ h ∣ r)
    (hodd : (r / 2 ^ h) % 2 = 1)
    (hlo : 12 * (2 ^ h) ^ 3 ≤ r + 2 * 2 ^ h) (hhi : r + 2 * 2 ^ h ≤ 16 * (2 ^ h) ^ 3) :
    SumOfAtMost 3 6 r := by
  set H := 2 ^ h with hH
  have hH0 : 0 < H := by positivity
  have hH64 : 64 ≤ H := by
    rw [hH, show (64 : ℕ) = 2 ^ 6 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) hh
  obtain ⟨s, rfl⟩ := hdiv
  have hs : (H * s) / H = s := Nat.mul_div_cancel_left s hH0
  rw [hs] at hodd
  have hs1 : 12 * H ^ 2 ≤ s + 2 := by
    have : H * (12 * H ^ 2) ≤ H * (s + 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hH0
  have hs2 : s + 2 ≤ 16 * H ^ 2 := by
    have : H * (s + 2) ≤ H * (16 * H ^ 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hH0
  set m := s + 2 - 12 * H ^ 2 with hm
  have hmH : m ≤ 4 * H ^ 2 := by omega
  have hmodd : m % 2 = 1 := by
    have : (12 * H ^ 2) % 2 = 0 := by omega
    omega
  have hrm : (H * s : ℤ) = 12 * (H : ℤ) ^ 3 - 2 * H + H * m := by
    have : (m : ℤ) = s + 2 - 12 * H ^ 2 := by rw [hm]; push_cast [hs1]; ring
    rw [this]; ring
  obtain ⟨x, y, z, hxyz, hx⟩ := hcap m hmodd
  have hmz : (m : ℤ) ≤ 4 * (H : ℤ) ^ 2 := by exact_mod_cast hmH
  have hH64z : (64 : ℤ) ≤ H := by exact_mod_cast hH64
  have hx2 := sq_nonneg x; have hy2 := sq_nonneg y; have hz2 := sq_nonneg z
  have hxH : x ^ 2 ≤ (H : ℤ) ^ 2 := by
    rcases hx with hx | hx
    · nlinarith
    · have : (m : ℤ) ≤ 2155 := by exact_mod_cast hx
      nlinarith
  have bx : x.natAbs ≤ 1 * H := by
    have : x ^ 2 ≤ ((1 * H : ℕ) : ℤ) ^ 2 := by push_cast; linarith
    have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
  have by' : y.natAbs ≤ 2 * H := by
    have : y ^ 2 ≤ ((2 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
  have bz : z.natAbs ≤ 3 * H := by
    have : z ^ 2 ≤ ((3 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
  refine six_of_centres (H * s) H 1 2 3 x y z bx by' bz ?_
  push_cast; rw [hrm, ← hxyz]; ring

/-- **Reduction to the low rows and the odd cap.** -/
theorem seven_of_rows (hlow : RowsLow) (hcap : OddCap) : ∀ n : ℕ, SumOfAtMost 3 7 n := by
  apply seven_of_rowHyp
  intro h r hh hP hlo hhi
  by_cases hH : 2 ^ h ∣ r
  · obtain ⟨s, rfl⟩ := hH
    rcases Nat.even_or_odd s with ⟨t, ht⟩ | hodd
    · -- row 0
      apply six_window_even h _ ⟨t, by rw [ht]; ring⟩ hlo hhi
    · -- row 16
      exact row16_of_oddCap hcap h _ (by omega) ⟨s, rfl⟩
        (by rw [Nat.mul_div_cancel_left s (by positivity)]; exact Nat.odd_iff.mp hodd) hlo hhi
  · exact hlow h r hh hP hH hlo hhi

end Tetrahedral
