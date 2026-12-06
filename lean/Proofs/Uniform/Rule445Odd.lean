import Proofs.Uniform.Centres

/-!
# Odd targets for the (4,4,5) centres

`rep_445` needs `4 ∣ m`.  Two odd progressions:
* `m ≡ 5 (mod 20)`: `m = 5M`, `M ≡ 1 (mod 4)`, `M = a² + 4b² + 4c²` (`rep_144_one`),
  `5M = 4(b+2c)² + 4(2b-c)² + 5a²`.
* `m ≡ 9 (mod 36)`: `m = 9M`, `M ≡ 1 (mod 4)`, `M = x² + y² + 5z²` (`G_rep`); either `x, y` even (scale by 3) or
  `z` and (say) `y` even, and `(2x+5z)² + 5(x-2z)² = 9(x² + 5z²)`.
`m ≡ 2 (mod 4)` is never `4X² + 4Y² + 5Z²` (`not_rep_445_two`).
-/

namespace Tetrahedral

open Simplex

lemma notExc_of_mod4_one (M : ℕ) (h : M % 4 = 1) : ∀ e l : ℕ, M ≠ 4 ^ e * (8 * l + 7) := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · have : 4 ∣ M := ⟨4 ^ e * (8 * l + 7), by rw [he]; ring⟩
    omega

theorem rep_445_five (m : ℕ) (h : m % 20 = 5) : ∃ X Y Z : ℤ, 4 * X ^ 2 + 4 * Y ^ 2 + 5 * Z ^ 2 = m := by
  obtain ⟨a, b, c, habc⟩ := rep_144_one (m / 5) (by omega) (notExc_of_mod4_one _ (by omega))
  have hm : (m : ℤ) = 5 * ((m / 5 : ℕ) : ℤ) := by
    have : m = 5 * (m / 5) := by omega
    exact_mod_cast this
  exact ⟨b + 2 * c, 2 * b - c, a, by rw [hm, ← habc]; ring⟩

lemma zmod4_G_one : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + 5 * z ^ 2 = 1 →
    ((x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2)) ∨ ((y = 0 ∨ y = 2) ∧ (z = 0 ∨ z = 2)) ∨
    ((x = 0 ∨ x = 2) ∧ (z = 0 ∨ z = 2)) := by decide

theorem rep_445_nine (m : ℕ) (h : m % 36 = 9) : ∃ X Y Z : ℤ, 4 * X ^ 2 + 4 * Y ^ 2 + 5 * Z ^ 2 = m := by
  obtain ⟨k, hk⟩ : ∃ k, m = 9 * (4 * k + 1) := ⟨m / 36, by omega⟩
  obtain ⟨x, y, z, hG⟩ := G_rep (4 * k + 1) (notExc_of_mod4_one _ (by omega))
  have hm : (m : ℤ) = 9 * ((4 * k + 1 : ℕ) : ℤ) := by rw [hk]; push_cast; ring
  have m4 : ((x : ZMod 4)) ^ 2 + (y : ZMod 4) ^ 2 + 5 * (z : ZMod 4) ^ 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hG
    push_cast at this; rw [this, show (4 : ZMod 4) = 0 from rfl]; ring
  rcases zmod4_G_one _ _ _ m4 with ⟨ex, ey⟩ | ⟨ey, ez⟩ | ⟨ex, ez⟩
  · obtain ⟨X, hX⟩ := two_dvd_of_zmod4 x ex
    obtain ⟨Y, hY⟩ := two_dvd_of_zmod4 y ey
    exact ⟨3 * X, 3 * Y, 3 * z, by rw [hm, ← hG, hX, hY]; ring⟩
  · obtain ⟨Y, hY⟩ := two_dvd_of_zmod4 y ey
    obtain ⟨Z, hZ⟩ := two_dvd_of_zmod4 z ez
    -- 2x + 5z = 2(x + 5Z), 3y = 2(3Y)
    exact ⟨x + 5 * Z, 3 * Y, x - 2 * z, by rw [hm, ← hG, hY, hZ]; ring⟩
  · obtain ⟨X, hX⟩ := two_dvd_of_zmod4 x ex
    obtain ⟨Z, hZ⟩ := two_dvd_of_zmod4 z ez
    exact ⟨y + 5 * Z, 3 * X, y - 2 * z, by rw [hm, ← hG, hX, hZ]; ring⟩

lemma zmod4_445 : ∀ X Y Z K : ZMod 4, 4 * X ^ 2 + 4 * Y ^ 2 + 5 * Z ^ 2 ≠ 4 * K + 2 := by decide

theorem not_rep_445_two (m : ℕ) (h : m % 4 = 2) (X Y Z : ℤ) : 4 * X ^ 2 + 4 * Y ^ 2 + 5 * Z ^ 2 ≠ m := by
  intro he
  obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
  rw [hk] at he
  have := congrArg (Int.cast : ℤ → ZMod 4) he
  push_cast at this
  exact zmod4_445 _ _ _ _ this

/-- Six-term (4,4,5) rule from any representation `4X² + 4Y² + 5Z² = m`, `m ≤ 64H²`. -/
theorem six_445_of_rep (H m r : ℕ) (hr : 3 * r + 13 * H = 253 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (hrep : ∃ X Y Z : ℤ, 4 * X ^ 2 + 4 * Y ^ 2 + 5 * Z ^ 2 = m) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := hrep
  have hmz : (m : ℤ) ≤ 64 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 4 4 5 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 13 * H : ℤ) = 253 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

/-- **Rule (4,4,5), class `5 mod 20`.** -/
theorem six_rule_445_five (H m r : ℕ) (hr : 3 * r + 13 * H = 253 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (h : m % 20 = 5) : SumOfAtMost 3 6 r :=
  six_445_of_rep H m r hr hm (rep_445_five m h)

/-- **Rule (4,4,5), class `9 mod 36`.** -/
theorem six_rule_445_nine (H m r : ℕ) (hr : 3 * r + 13 * H = 253 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (h : m % 36 = 9) : SumOfAtMost 3 6 r :=
  six_445_of_rep H m r hr hm (rep_445_nine m h)

end Tetrahedral

#print axioms Tetrahedral.six_rule_445_five
#print axioms Tetrahedral.six_rule_445_nine
#print axioms Tetrahedral.not_rep_445_two
