import Proofs.Uniform.CheckRules

/-!
# Rule dispatch with `μ = m mod 256` (finer valuation)

Same nine rules as `CheckRules`; the non-exceptional test reads `N mod 256`:
`safe4 μ`: 2-adic valuation `v` of `μ` with `μ ≢ 0 (mod 256)`, `v` odd, or `v ∈ {0,2,4}` with odd part `≢ 7 (mod 8)`,
or `v = 6` with odd part `≡ 1 (mod 4)`.
-/

namespace Tetrahedral

open Simplex

def safe4 (μ : ℕ) : Bool :=
  (μ % 2 == 1 && μ % 8 != 7) || μ % 4 == 2 || (μ % 8 == 4 && μ % 32 != 28) || μ % 16 == 8 ||
    (μ % 64 == 16 && μ % 128 != 112) || μ % 64 == 32 || μ % 256 == 64 || μ % 256 == 128

lemma notExc_of_safe4 (N : ℕ) (h : safe4 (N % 256) = true) : ∀ e l : ℕ, N ≠ 4 ^ e * (8 * l + 7) := by
  intro e l he
  simp only [safe4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases e with _ | _ | _ | _ | e
  · simp at he; omega
  · simp at he; omega
  · simp at he; omega
  · simp at he; omega
  · have : 256 ∣ N := ⟨4 ^ e * (8 * l + 7), by rw [he]; ring⟩
    omega

def rCls4 (rid μ : ℕ) : Bool :=
  match rid with
  | 0 => safe4 μ
  | 1 => safe4 ((5 * μ) % 256)
  | 2 => (μ % 4 == 0 || μ % 4 == 1) && safe4 μ
  | 3 => μ % 4 == 0 && safe4 μ
  | 4 => μ % 8 == 7
  | 5 => μ % 8 == 7
  | 6 => μ % 4 == 0 && safe4 ((5 * μ) % 256)
  | 7 => safe4 ((2 * μ) % 256)
  | 8 => safe4 μ
  | _ => false

lemma mod256_mul (k m : ℕ) : (k * m) % 256 = (k * (m % 256)) % 256 := by
  rw [Nat.mul_mod, Nat.mul_mod k (m % 256), Nat.mod_mod]

theorem rule_six4 (rid H m r : ℕ) (hr : 3 * r + rSum1 rid * H = rSum3 rid * H ^ 3 + 3 * H * m)
    (hm : m ≤ rCap rid * H ^ 2) (hc : rCls4 rid (m % 256) = true) : SumOfAtMost 3 6 r := by
  match rid with
  | 0 =>
    simp only [rCls4] at hc
    exact six_of_divisor r H m (by simpa [rCap] using hm) (notExc_of_safe4 m hc)
      (by have := six_mul_tet H; simp only [rSum1, rSum3] at hr
          have h6 : (6 * tet H : ℤ) = (H : ℤ) ^ 3 - H := six_mul_tet_int H
          have : (3 * r + 3 * H : ℤ) = 3 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
          have : (r : ℤ) = 6 * tet H + H * m := by linarith
          exact_mod_cast this)
  | 1 =>
    simp only [rCls4] at hc
    exact six_rule_115 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (notExc_of_safe4 _ (by rw [mod256_mul]; exact hc))
  | 2 =>
    simp only [rCls4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    exact six_rule_144c1 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (by omega) (notExc_of_safe4 m hc.2)
  | 3 =>
    simp only [rCls4, Bool.and_eq_true, beq_iff_eq] at hc
    exact six_rule_144 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (by omega) (notExc_of_safe4 m hc.2)
  | 4 =>
    simp only [rCls4, beq_iff_eq] at hc
    exact six_rule_225 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm) (by omega)
  | 5 =>
    simp only [rCls4, beq_iff_eq] at hc
    exact six_rule_258 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm) (by omega)
  | 6 =>
    simp only [rCls4, Bool.and_eq_true, beq_iff_eq] at hc
    exact six_rule_445 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (by omega) (notExc_of_safe4 _ (by rw [mod256_mul]; exact hc.2))
  | 7 =>
    simp only [rCls4] at hc
    exact six_rule_112 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm)
      (notExc_of_safe4 _ (by rw [mod256_mul]; exact hc))
  | 8 =>
    simp only [rCls4] at hc
    exact six_rule_122 H m r (by simpa [rSum1, rSum3] using hr) (by simpa [rCap] using hm) (notExc_of_safe4 m hc)
  | _ + 9 => simp [rCls4] at hc

end Tetrahedral
