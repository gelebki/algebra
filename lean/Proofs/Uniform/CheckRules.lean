import Proofs.Uniform.Centres

/-!
# Rule dispatch for the band checker

Nine rules with Lean proofs, each given by centres `c = (c₁,c₂,c₃)`, a cap (`m ≤ cap·H²`) and a Boolean class test on
`μ = m mod 64` that implies the hypotheses of the rule's theorem.

| id | centres | cap | class test on μ = m mod 64 | theorem |
|---|---|---|---|---|
| 0 | (1,1,1) | 1 | safe μ | `six_of_divisor` |
| 1 | (1,1,5) | 1 | safe (5μ mod 64) | `six_rule_115` |
| 2 | (1,4,4) | 1 | μ%4 ∈ {0,1} ∧ safe μ | `six_rule_144c1` |
| 3 | (1,4,4) | 3 | μ%4 = 0 ∧ safe μ | `six_rule_144` |
| 4 | (2,2,5) | 8 | μ%8 = 7 | `six_rule_225` |
| 5 | (2,5,8) | 8 | μ%8 = 7 | `six_rule_258` |
| 6 | (4,4,5) | 64 | μ%4 = 0 ∧ safe (5μ mod 64) | `six_rule_445` |
| 7 | (1,1,2) | 1 | safe (2μ mod 64) | `six_rule_112` |
| 8 | (1,2,2) | 1 | safe μ | `six_rule_122` |

`safe μ`: μ odd with μ%8 ≠ 7, or μ ≡ 2 (mod 4), or μ%32 ∈ {4,12,20}, or μ ≡ 8 (mod 16), or μ = 32.
`notExc_of_safe`: `safe (N mod 64)` ⇒ `N ≠ 4^e(8l+7)`.
-/

namespace Tetrahedral

open Simplex

def safeB (μ : ℕ) : Bool :=
  (μ % 2 == 1 && μ % 8 != 7) || μ % 4 == 2 || μ % 32 == 4 || μ % 32 == 12 || μ % 32 == 20 || μ % 16 == 8 || μ == 32

lemma notExc_of_safe (N : ℕ) (h : safeB (N % 64) = true) : ∀ e l : ℕ, N ≠ 4 ^ e * (8 * l + 7) := by
  intro e l he
  simp only [safeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases e with _ | _ | _ | e
  · simp at he; omega
  · simp at he; omega
  · simp at he; omega
  · have : 64 ∣ N := ⟨4 ^ e * (8 * l + 7), by rw [he]; ring⟩
    omega

/-- Rule (1,1,5). -/
theorem six_rule_115 (H m r : ℕ) (hr : 3 * r + 7 * H = 127 * H ^ 3 + 3 * H * m) (hm : m ≤ H ^ 2)
    (hne : ∀ e l : ℕ, 5 * m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := G_rep m hne
  have hmz : (m : ℤ) ≤ (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 1 1 5 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 7 * H : ℤ) = 127 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

/-- Rule (1,4,4) with cap `H²`, classes `m ≡ 0, 1 (mod 4)`. -/
theorem six_rule_144c1 (H m r : ℕ) (hr : 3 * r + 9 * H = 129 * H ^ 3 + 3 * H * m) (hm : m ≤ H ^ 2)
    (h4 : m % 4 = 0 ∨ m % 4 = 1) (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  rcases h4 with h0 | h1
  · exact six_rule_144 H m r hr (by nlinarith) (Nat.dvd_of_mod_eq_zero h0) hne
  · obtain ⟨X, Y, Z, hXYZ⟩ := rep_144_one m h1 hne
    have hmz : (m : ℤ) ≤ (H : ℤ) ^ 2 := by exact_mod_cast hm
    refine six_of_centres r H 1 4 4 X Y Z ?_ ?_ ?_ ?_
    · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
    · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
    · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
    · have hrz : (3 * r + 9 * H : ℤ) = 129 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
      push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

/-- Rule (2,5,8) (`m = 2X² + 5Y² + 8Z²` for `m ≡ 7 mod 8`). -/
theorem six_rule_258 (H m r : ℕ) (hr : 3 * r + 15 * H = 645 * H ^ 3 + 3 * H * m) (hm : m ≤ 8 * H ^ 2)
    (h7 : m % 8 = 7) : SumOfAtMost 3 6 r := by
  obtain ⟨x, y, z, hG⟩ := G_rep m (notExc_of_mod8_G _ (by omega))
  obtain ⟨X, Y, Z, hXYZ⟩ := v12_form m x y z hG (by omega)
  have hmz : (m : ℤ) ≤ 8 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 2 5 8 Z Y X ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · have hrz : (3 * r + 15 * H : ℤ) = 645 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

/-- Rule data. -/
def rSum3 : ℕ → ℕ | 0 => 3 | 1 => 127 | 2 => 129 | 3 => 129 | 4 => 141 | 5 => 645 | 6 => 253 | 7 => 10 | _ => 17
def rSum1 : ℕ → ℕ | 0 => 3 | 1 => 7 | 2 => 9 | 3 => 9 | 4 => 9 | 5 => 15 | 6 => 13 | 7 => 4 | _ => 5
def rCap : ℕ → ℕ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 8 | 5 => 8 | 6 => 64 | 7 => 1 | _ => 1
def rCls (rid μ : ℕ) : Bool :=
  match rid with
  | 0 => safeB μ
  | 1 => safeB ((5 * μ) % 64)
  | 2 => (μ % 4 == 0 || μ % 4 == 1) && safeB μ
  | 3 => μ % 4 == 0 && safeB μ
  | 4 => μ % 8 == 7
  | 5 => μ % 8 == 7
  | 6 => μ % 4 == 0 && safeB ((5 * μ) % 64)
  | 7 => safeB ((2 * μ) % 64)
  | 8 => safeB μ
  | _ => false

lemma mod64_mul (k m : ℕ) : (k * m) % 64 = (k * (m % 64)) % 64 := by
  rw [Nat.mul_mod, Nat.mul_mod k (m % 64), Nat.mod_mod]

/-- **Dispatch.** -/
theorem rule_six (rid H m r : ℕ) (hr : 3 * r + rSum1 rid * H = rSum3 rid * H ^ 3 + 3 * H * m)
    (hm : m ≤ rCap rid * H ^ 2) (hc : rCls rid (m % 64) = true) : SumOfAtMost 3 6 r := by
  match rid with
  | 0 =>
    simp only [rCls] at hc
    exact six_of_divisor r H m (by simpa [rCap] using hm) (notExc_of_safe m hc)
      (by have := six_mul_tet H; simp only [rSum1, rSum3] at hr
          have h6 : (6 * tet H : ℤ) = (H : ℤ) ^ 3 - H := six_mul_tet_int H
          have : (3 * r + 3 * H : ℤ) = 3 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
          have : (r : ℤ) = 6 * tet H + H * m := by linarith
          exact_mod_cast this)
  | 1 =>
    simp only [rCls] at hc
    exact six_rule_115 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (notExc_of_safe _ (by rw [mod64_mul]; exact hc))
  | 2 =>
    simp only [rCls, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    exact six_rule_144c1 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (by omega) (notExc_of_safe m hc.2)
  | 3 =>
    simp only [rCls, Bool.and_eq_true, beq_iff_eq] at hc
    exact six_rule_144 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (by omega) (notExc_of_safe m hc.2)
  | 4 =>
    simp only [rCls, beq_iff_eq] at hc
    exact six_rule_225 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm) (by omega)
  | 5 =>
    simp only [rCls, beq_iff_eq] at hc
    exact six_rule_258 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm) (by omega)
  | 6 =>
    simp only [rCls, Bool.and_eq_true, beq_iff_eq] at hc
    exact six_rule_445 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (by omega) (notExc_of_safe _ (by rw [mod64_mul]; exact hc.2))
  | 7 =>
    simp only [rCls] at hc
    exact six_rule_112 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (notExc_of_safe _ (by rw [mod64_mul]; exact hc))
  | 8 =>
    simp only [rCls] at hc
    exact six_rule_122 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm) (notExc_of_safe m hc)
  | _ + 9 => simp [rCls] at hc

end Tetrahedral
