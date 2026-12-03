import Proofs.SeriesMost2

/-!
# Assembly, step 1: counting zeros of `r₅` in a window

For `n` in a window where the singular integral is large, `r₅(n) = 0` forces either a small
singular series (few such `n`, by `SS_most_uniform`) or a large error `E(n)` (few such `n`, by
Chebyshev and the mean-square bound for `E`).
-/

namespace Weyl

open Complex Finset

lemma count_le_var' (S : Finset ℕ) (f : ℕ → ℂ) (T : ℝ) (hT : 0 < T) :
    (#{n ∈ S | T ≤ ‖f n‖} : ℝ) * T ^ 2 ≤ ∑ n ∈ S, ‖f n‖ ^ 2 := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
  refine sum_le_sum fun n _ => ?_
  split_ifs with h
  · simp only [Nat.cast_one, one_mul]; exact pow_le_pow_left₀ hT.le h 2
  · positivity

set_option maxHeartbeats 1000000 in
theorem count_window (X N P L R A lo H Q₂ k : ℕ) (hX : 1 ≤ X) (hN5 : 5 * X ^ 3 < N) (hL : 0 < L)
    (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N) (hA : A ≤ X) (hR : 6 * L * R ≤ N)
    (hwin : ∀ n ∈ Ico lo (lo + H), 4 * Q A + R ≤ (n : ℤ) ∧ (n : ℤ) + R ≤ Q X ∧ n < N)
    (hQ : 3 ≤ Q₂) (hk : 0 < k) (hH : 1 ≤ H) (hkP : k ≤ P / Q₂.factorial ^ k)
    (T : ℝ) (hT0 : 0 < T)
    (hT : T ≤ 1 / (6 * (m0 Q₂ : ℝ) ^ 4) / 4 * ((L : ℝ) / (4 * N) * (A ^ 4 * (R / X ^ 2) : ℕ)) -
      (Fr P).card * (2 * (L : ℝ) / N) * (5 * (X : ℝ) ^ 4 * errB X N P L)) :
    (#{n ∈ Ico lo (lo + H) | rs 5 X (n : ℕ) = 0} : ℝ) ≤
      (4 * (H * Tl Q₂ P + (P : ℝ) ^ 6 / 2) +
        16 / (1 / (6 * (m0 Q₂ : ℝ) ^ 4)) ^ 2 * (H * Tl k P + (P : ℝ) ^ 6 / 2)) +
      (∑ n ∈ range N, ‖Ew X N P L n‖ ^ 2) / T ^ 2 := by
  set c : ℝ := 1 / (6 * (m0 Q₂ : ℝ) ^ 4) with hc
  have hc0 : 0 < c := by have := m0_pos Q₂; positivity
  have hN : 0 < N := by omega
  set Jl : ℝ := (L : ℝ) / (4 * N) * (A ^ 4 * (R / X ^ 2) : ℕ) with hJl
  have hJl0 : 0 ≤ Jl := by positivity
  set ER : ℝ := (Fr P).card * (2 * (L : ℝ) / N) * (5 * (X : ℝ) ^ 4 * errB X N P L)
  have hsub : {n ∈ Ico lo (lo + H) | rs 5 X (n : ℕ) = 0} ⊆
      {n ∈ Ico lo (lo + H) | ‖SS P n‖ < c / 4} ∪ {n ∈ range N | T ≤ ‖Ew X N P L n‖} := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    by_cases hs : ‖SS P n‖ < c / 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hn1, hs⟩)
    push Not at hs
    obtain ⟨hlo, hhi, hnN⟩ := hwin n hn1
    refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hnN, ?_⟩)
    have hJ := J_lower X N L R A n hX hN hL hR hA hlo hhi
    have hdec := rs_eq X N P L n hN5 hnN
    rw [hn2] at hdec
    have hEw : Ew X N P L n = -Rw X N P L n := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; simpa using hdec.symm
    have hmain := Rw_main X N P L n hN hL hdiv
    have h1 : c / 4 * Jl ≤ ‖SS P n * Jw 5 X N L n‖ := by
      rw [norm_mul]
      exact mul_le_mul hs (le_trans hJ (Complex.re_le_norm _)) hJl0 (norm_nonneg _)
    have h2 := norm_sub_norm_le (SS P n * Jw 5 X N L n) (SS P n * Jw 5 X N L n - Rw X N P L n)
    rw [sub_sub_cancel, norm_sub_rev] at h2
    rw [hEw, norm_neg]
    linarith
  have hc1 := card_le_card hsub
  have hc2 := card_union_le {n ∈ Ico lo (lo + H) | ‖SS P n‖ < c / 4}
    {n ∈ range N | T ≤ ‖Ew X N P L n‖}
  have v1 := SS_most_uniform P Q₂ k lo H hQ hk hH hkP
  have v2 := count_le_var' (range N) (fun n => Ew X N P L n) T hT0
  have e2 : (#{n ∈ range N | T ≤ ‖Ew X N P L n‖} : ℝ) ≤
      (∑ n ∈ range N, ‖Ew X N P L n‖ ^ 2) / T ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact v2
  have : (#{n ∈ Ico lo (lo + H) | rs 5 X (n : ℕ) = 0} : ℝ) ≤
      #{n ∈ Ico lo (lo + H) | ‖SS P n‖ < c / 4} + #{n ∈ range N | T ≤ ‖Ew X N P L n‖} := by
    exact_mod_cast le_trans hc1 hc2
  linarith

end Weyl

#print axioms Weyl.count_window
