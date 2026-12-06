import Proofs.Uniform.Rule445Odd

/-!
# Complementary cover at one (4,4,5) slot: (4,4,5) odd rules and (4,5,5)

Same scale `H` and same seventh index: `m₄₅₅ = m₄₄₅ − (61H² − 1)/3` (exact; `Σc³` 253 vs 314, `Σc` 13 vs 14).
For `H` even, `3 ∤ H`, `H² ≡ 1 (mod 5)` and `m₄₄₅ ≡ 1 (mod 4)`:
`m₄₅₅ ≡ 0 (mod 4)`, `m₄₅₅ ≡ m₄₄₅ (mod 5)`.  Hence
* `m₄₄₅ ≡ 0 (mod 5)`: rule `445_five`;
* `m₄₄₅ ≡ 1, 4 (mod 5)` and `61H² ≤ 3m₄₄₅ + 1`: rule (4,5,5) whenever `m₄₅₅` is not `4^e(8l+7)`.
-/

namespace Tetrahedral

open Simplex

theorem six_445_pair (H m r : ℕ) (hr : 3 * r + 13 * H = 253 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (h1 : m % 4 = 1) (hH2 : 2 ∣ H) (hH3 : H % 3 ≠ 0) (hH5 : H ^ 2 % 5 = 1)
    (hcase : m % 5 = 0 ∨ ((m % 5 = 1 ∨ m % 5 = 4) ∧ 61 * H ^ 2 ≤ 3 * m + 1 ∧
      ∀ e l : ℕ, m - (61 * H ^ 2 - 1) / 3 ≠ 4 ^ e * (8 * l + 7))) :
    SumOfAtMost 3 6 r := by
  rcases hcase with h0 | ⟨h5, hw, hne⟩
  · exact six_rule_445_five H m r hr hm (by omega)
  · have hH0 : 0 < H := by rcases Nat.eq_zero_or_pos H with e | e <;> simp_all
    set Q := H ^ 2 with hQ
    have hQ3 : Q % 3 = 1 := by
      have : H % 3 = 1 ∨ H % 3 = 2 := by omega
      rw [hQ, pow_two]; rcases this with e | e <;> simp [Nat.mul_mod, e]
    have hQ4 : Q % 4 = 0 := by
      obtain ⟨h, rfl⟩ := hH2; rw [hQ]; ring_nf; omega
    have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_pow _ _ hH0
    set x := (61 * Q - 1) / 3 with hx
    have hx3 : 3 * x + 1 = 61 * Q := by omega
    have hxm : x ≤ m := by omega
    set m' := m - x with hm'
    have hr' : 3 * r + 14 * H = 314 * H ^ 3 + 3 * H * m' := by
      have e : m = m' + x := by omega
      have hrz : (3 * r + 13 * H : ℤ) = 253 * H ^ 3 + 3 * H * (m' + x) := by
        have : (3 * r + 13 * H : ℤ) = 253 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
        rw [this, e]; push_cast; ring
      have hxz : (3 * x + 1 : ℤ) = 61 * H ^ 2 := by rw [hQ] at hx3; exact_mod_cast hx3
      have : (3 * r + 14 * H : ℤ) = 314 * H ^ 3 + 3 * H * m' := by linear_combination hrz + (H : ℤ) * hxz
      exact_mod_cast this
    have hx4 : x % 4 = 1 := by omega
    have hx5 : x % 5 = 0 := by omega
    have hcap : m' ≤ 64 * H ^ 2 := by omega
    exact six_rule_455 H m' r hr' hcap (by omega) (by omega) hne

end Tetrahedral

#print axioms Tetrahedral.six_445_pair
