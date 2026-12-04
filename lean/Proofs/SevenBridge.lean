import Proofs.SevenRange
import Proofs.VietaSeven
import Proofs.Cert4.Four_full

/-!
# Seven tetrahedral numbers below 6·10²⁶, and for every n under a split-prime hypothesis

1. **Four-term base.** Every `n ∈ [343868, 248019763]` is a sum of at most four tetrahedral numbers.
   * `[343868, 2·10⁶]` comes from `four_base` (bitmask, `SevenRange`).
   * `[1997620, 248019763]` comes from `four_full` (block certificates, `Cert4`).
2. **Three interval extensions** (`extend`) give seven terms for every `n ≤ 600034713267865034226469569`,
   in particular for every `n < 6·10²⁶`.
3. **Conditional theorem.** Assume `SplitPrimeHyp`: every `n ≥ 6·10²⁶` that is not a single
   tetrahedral number has a prime `p` with `4n ≤ p³`, `113 p³ ≤ 648 n`, and three distinct roots of
   `x³ − x ≡ 6n (mod p)`. Then every `n` is a sum of at most seven tetrahedral numbers.
   On paper (research/sevens/grh/grh_bridge.md), GRH for the splitting fields of `X³ − X − 6n`,
   together with Grenié–Molteni's explicit Chebotarev theorem, implies `SplitPrimeHyp`. That
   analytic argument is **not** formalised.
-/

namespace Tetrahedral

open Simplex

theorem four_upto_B (n : ℕ) (h1 : 343868 ≤ n) (h2 : n ≤ 248019763) : SumOfAtMost 3 4 n := by
  rcases Nat.lt_or_ge n 2000001 with h | h
  · exact four_base n h1 (by omega)
  · exact four_full n (by omega) h2

lemma b1 : (22257 : ℕ).choose 2 = 247675896 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma b1' : (22257 + 1 : ℕ).choose 3 = 1837590031056 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma b2 : (1917205 : ℕ).choose 2 = 1837836547410 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma b2' : (1917205 + 1 : ℕ).choose 3 = 1174503751904578820 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma b3 : (1532648420 : ℕ).choose 2 = 1174505588897923990 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma b3' : (1532648420 + 1 : ℕ).choose 3 = 600034712093359444483839930 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

theorem five_upto_B (n : ℕ) (hn : n ≤ 1837838050819) : SumOfAtMost 3 5 n := by
  rcases Nat.lt_or_ge n 343868 with h | h
  · exact five_head n h
  · exact extend 4 343868 248019763 22257 (by norm_num) (by norm_num) (by have := b1; omega)
      (fun r h1 h2 => four_upto_B r h1 h2) n h (by have := b1'; omega)

theorem six_upto_B (n : ℕ) (hn : n ≤ 1174505589742629639) : SumOfAtMost 3 6 n :=
  extend 5 0 1837838050819 1917205 (by norm_num) (by norm_num) (by have := b2; omega)
    (fun r _ h2 => five_upto_B r h2) n (Nat.zero_le _) (by have := b2'; omega)

theorem seven_upto_B (n : ℕ) (hn : n ≤ 600034713267865034226469569) : SumOfAtMost 3 7 n :=
  extend 6 0 1174505589742629639 1532648420 (by norm_num) (by norm_num) (by have := b3; omega)
    (fun r _ h2 => six_upto_B r h2) n (Nat.zero_le _) (by have := b3'; omega)

/-- **Unconditional:** every `n < 6·10²⁶` is a sum of at most seven tetrahedral numbers. -/
theorem seven_below_6e26 (n : ℕ) (hn : n < 6 * 10 ^ 26) : SumOfAtMost 3 7 n :=
  seven_upto_B n (by norm_num at hn ⊢; omega)

/-- The restricted split-prime hypothesis (implied by GRH on paper; not formalised). -/
def SplitPrimeHyp : Prop :=
  ∀ n : ℕ, 6 * 10 ^ 26 ≤ n → ¬ SumOfAtMost 3 1 n →
    ∃ m r₁ r₂ r₃ : ℕ, (2 * m + 1).Prime ∧ 5 ≤ 2 * m + 1 ∧
      4 * n ≤ (2 * m + 1) ^ 3 ∧ 113 * (2 * m + 1) ^ 3 ≤ 648 * n ∧
      r₁ < 2 * m + 1 ∧ r₂ < 2 * m + 1 ∧ r₃ < 2 * m + 1 ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      ((2 * m + 1 : ℕ) : ℤ) ∣ (r₁ : ℤ) ^ 3 - r₁ - 6 * n ∧
      ((2 * m + 1 : ℕ) : ℤ) ∣ (r₂ : ℤ) ^ 3 - r₂ - 6 * n ∧
      ((2 * m + 1 : ℕ) : ℤ) ∣ (r₃ : ℤ) ^ 3 - r₃ - 6 * n

/-- The window inequalities of `seven_of_prime` follow from `4n ≤ p³` and `113p³ ≤ 648n`. -/
lemma window_of_cubes (n m : ℕ) (h4 : 4 * n ≤ (2 * m + 1) ^ 3) (h113 : 113 * (2 * m + 1) ^ 3 ≤ 648 * n) :
    ((2 * m + 1) * (m * (m + 1) / 2) : ℕ) + Q ((2 * (2 * m + 1) / 3 : ℕ) : ℤ) ≤ (n : ℤ) ∧
    n ≤ (2 * m + 1) * (m * (m + 1) / 2) + (2 * m + 1) * ((m + 1) * (m + 2) / 2) := by
  have t1 := two_T m
  have t2 := two_T (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring] at t2
  constructor
  · set k : ℕ := 2 * (2 * m + 1) / 3
    have hk : 3 * k ≤ 2 * (2 * m + 1) := Nat.mul_div_le _ 3 |>.trans' (by omega) |> fun h => by
      have := Nat.div_mul_le_self (2 * (2 * m + 1)) 3; simp only [k]; linarith
    have h6 := six_Q (k : ℤ)
    have hk3 : (27 : ℤ) * (k : ℤ) ^ 3 ≤ 8 * (2 * m + 1 : ℤ) ^ 3 := by
      have : (3 * (k : ℤ)) ≤ 2 * (2 * m + 1) := by exact_mod_cast hk
      have h0 : (0 : ℤ) ≤ 3 * k := by positivity
      have := pow_le_pow_left₀ h0 this 3
      nlinarith
    have hQ : 6 * Q (k : ℤ) ≤ (k : ℤ) ^ 3 := by have : (0 : ℤ) ≤ k := by positivity
                                                nlinarith
    have hT : (8 : ℤ) * ((2 * m + 1) * (m * (m + 1) / 2) : ℕ) ≤ (2 * m + 1 : ℤ) ^ 3 := by
      have : (2 * (m * (m + 1) / 2) : ℤ) = (m : ℤ) * (m + 1) := by exact_mod_cast t1
      push_cast; nlinarith
    have hn : (113 : ℤ) * (2 * m + 1) ^ 3 ≤ 648 * n := by exact_mod_cast h113
    nlinarith
  · have hsum : (2 * m + 1) * (m * (m + 1) / 2) + (2 * m + 1) * ((m + 1) * (m + 2) / 2)
        = (2 * m + 1) * (m + 1) ^ 2 := by
      have : m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) ^ 2 := by nlinarith
      rw [← mul_add, this]
    rw [hsum]
    have : (2 * m + 1) ^ 3 ≤ 4 * ((2 * m + 1) * (m + 1) ^ 2) := by nlinarith
    omega

/-- **Conditional:** under `SplitPrimeHyp`, every `n` is a sum of at most seven tetrahedral numbers. -/
theorem seven_all_of_splitPrime (H : SplitPrimeHyp) (n : ℕ) : SumOfAtMost 3 7 n := by
  rcases Nat.lt_or_ge n (6 * 10 ^ 26) with h | h
  · exact seven_below_6e26 n h
  · by_cases h1 : SumOfAtMost 3 1 n
    · obtain ⟨l, hl, he, hs⟩ := h1
      exact ⟨l, by omega, he, hs⟩
    · obtain ⟨m, r₁, r₂, r₃, hp, h5, h4, h113, a1, a2, a3, d12, d13, d23, f1, f2, f3⟩ := H n h h1
      obtain ⟨hlo, hhi⟩ := window_of_cubes n m h4 h113
      exact seven_of_prime n m r₁ r₂ r₃ hp h5 a1 a2 a3 d12 d13 d23 f1 f2 f3 hlo hhi

end Tetrahedral

#print axioms Tetrahedral.seven_below_6e26
#print axioms Tetrahedral.seven_all_of_splitPrime
