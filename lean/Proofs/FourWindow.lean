import Proofs.FourMainE
import Proofs.FourMainS
import Proofs.FourExplicit
import Proofs.SeriesMost4

/-!
# Almost-all-4: zeros of `r₄` in a window

If `r₄(n) = 0` then `E(n) = −R_w(n)`; where the singular series is `≥ c/4` and the main-term
error is `≤ (c/8)·J₀`, this forces `‖E(n)‖ ≥ c·J₀/8`, and Chebyshev counts those `n`.
-/

namespace Weyl

open Finset

theorem window_bad (a₁ a₂ : ℤ) (R N Λ₀ L A Hh : ℕ) (hwin : A + Hh ≤ N) (c J0 ErrM : ℝ)
    (hc : 0 < c) (hJ0 : 0 < J0)
    (hJ : ∀ n ∈ Ico A (A + Hh), J0 ≤ (J4w a₁ a₂ R N L n).re)
    (hM : ∀ n ∈ Ico A (A + Hh), ‖Rw4 a₁ a₂ R N Λ₀ L n - SS4 Λ₀ n * J4w a₁ a₂ R N L n‖ ≤ ErrM)
    (hErr : ErrM ≤ c / 8 * J0)
    (hdec : ∀ n ∈ Ico A (A + Hh),
      (r4 a₁ a₂ R (n : ℤ) : ℂ) = Rw4 a₁ a₂ R N Λ₀ L n + Ew4 a₁ a₂ R N Λ₀ L n) :
    (((Ico A (A + Hh)).filter (fun (n : ℕ) => r4 a₁ a₂ R (n : ℤ) = 0)).card : ℝ) ≤
      #{n ∈ Ico A (A + Hh) | ‖SS4 Λ₀ n‖ < c / 4} +
        (∑ n ∈ range N, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2) / (c * J0 / 8) ^ 2 := by
  set W := Ico A (A + Hh)
  set T := c * J0 / 8
  have hT : 0 < T := by positivity
  set B1 := W.filter (fun (n : ℕ) => ‖SS4 Λ₀ n‖ < c / 4)
  set B2 := W.filter (fun (n : ℕ) => r4 a₁ a₂ R (n : ℤ) = 0 ∧ T ≤ ‖Ew4 a₁ a₂ R N Λ₀ L n‖)
  have hsub : W.filter (fun (n : ℕ) => r4 a₁ a₂ R (n : ℤ) = 0) ⊆ B1 ∪ B2 := by
    intro n hn
    simp only [mem_filter] at hn
    obtain ⟨hnW, hr⟩ := hn
    simp only [mem_union, B1, B2, mem_filter]
    by_cases hS : ‖SS4 Λ₀ n‖ < c / 4
    · left; exact ⟨hnW, hS⟩
    · right
      refine ⟨hnW, hr, ?_⟩
      push Not at hS
      have hd := hdec n hnW
      rw [hr, Nat.cast_zero] at hd
      have hE : Ew4 a₁ a₂ R N Λ₀ L n = -Rw4 a₁ a₂ R N Λ₀ L n := by linear_combination -hd
      rw [hE, norm_neg]
      have hJn : J0 ≤ ‖J4w a₁ a₂ R N L n‖ := le_trans (hJ n hnW) (Complex.re_le_norm _)
      have h1 : c / 4 * J0 ≤ ‖SS4 Λ₀ n * J4w a₁ a₂ R N L n‖ := by
        rw [norm_mul]; exact mul_le_mul hS hJn hJ0.le (norm_nonneg _)
      have h2 := hM n hnW
      have h3 : ‖SS4 Λ₀ n * J4w a₁ a₂ R N L n‖ ≤
          ‖Rw4 a₁ a₂ R N Λ₀ L n‖ + ‖Rw4 a₁ a₂ R N Λ₀ L n - SS4 Λ₀ n * J4w a₁ a₂ R N L n‖ := by
        have := norm_sub_le (Rw4 a₁ a₂ R N Λ₀ L n) (Rw4 a₁ a₂ R N Λ₀ L n - SS4 Λ₀ n * J4w a₁ a₂ R N L n)
        rwa [sub_sub_cancel] at this
      simp only [T]; linarith
  have hB2 : (B2.card : ℝ) * T ^ 2 ≤ ∑ n ∈ range N, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2 := by
    have hB2W : B2 ⊆ range N := by
      intro n hn; simp only [B2, W, mem_filter, mem_Ico, mem_range] at hn ⊢; omega
    calc (B2.card : ℝ) * T ^ 2 = ∑ n ∈ B2, T ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B2, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          simp only [B2, mem_filter] at hn
          exact pow_le_pow_left₀ hT.le hn.2.2 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB2W fun _ _ _ => by positivity
  have hcard := le_trans (card_le_card hsub) (card_union_le B1 B2)
  have hB2' : (B2.card : ℝ) ≤ (∑ n ∈ range N, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2) / T ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact hB2
  calc _ ≤ ((B1.card + B2.card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by push_cast; linarith

end Weyl

#print axioms Weyl.window_bad
