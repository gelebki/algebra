import Proofs.CompleteSums
import Proofs.DivisorBound

/-!
# Major arcs: the Weyl sum for small `β`

On a major arc the Fejér weight drops below `1` away from the centre, so we need `f(β)` to be small
for small `β ≠ 0`. Weyl differencing (milestone a) gives, for `0 < |β| ≤ 1/(2X²)`,

  |f(β)|⁴ ≤ (2X+1)·[(4X+2)·X + 4D·(1 + log X²)/(2|β|)],

because then `‖β·n‖ = |β|·n` for every `n ≤ X²`.
-/

namespace Weyl

open Complex Finset

lemma nd_small (t : ℝ) (ht : |t| ≤ 1 / 2) : nd t = |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    unfold nd
    have hf : Int.fract t = t := by
      rw [Int.fract_eq_iff]; exact ⟨h, by linarith, 0, by simp⟩
    rw [hf]; exact min_eq_left (by linarith)
  · rw [← nd_neg, abs_of_nonpos h] at *
    have h' : 0 ≤ -t := by linarith
    unfold nd
    have hf : Int.fract (-t) = -t := by
      rw [Int.fract_eq_iff]; exact ⟨h', by linarith, 0, by simp⟩
    rw [hf]; exact min_eq_left (by linarith)

/-- **Small `β`.** For `0 < |β| ≤ 1/(2X²)`:
`|f(β)|⁴ ≤ (2X+1)·[(4X+2)X + 4D·(1 + log X²)/(2|β|)]`. -/
theorem small_beta (β : ℝ) (X : ℕ) (hβ0 : 0 < |β|) (hβ : |β| * (2 * (X : ℝ) ^ 2) ≤ 1)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ‖fQ β X‖ ^ 4 ≤ (2 * X + 1) * ((4 * X + 2) * X +
      4 * D * ((1 + Real.log ((X : ℝ) ^ 2)) / (2 * |β|))) := by
  have h1 := weyl_diff β X
  have h2 := double_sum_le β X D hD
  rw [f_eq_fQ] at h1
  have hsum : ∑ n ∈ range (X ^ 2), F X (β * ((n + 1 : ℕ) : ℝ)) ≤
      (1 + Real.log ((X : ℝ) ^ 2)) / (2 * |β|) := by
    have hterm : ∀ n ∈ range (X ^ 2), F X (β * ((n + 1 : ℕ) : ℝ)) ≤
        1 / (2 * |β|) * (1 / ((n : ℝ) + 1)) := by
      intro n hn
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
        have := mem_range.mp hn; exact_mod_cast (show n + 1 ≤ X ^ 2 by omega)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have habs : |β * ((n + 1 : ℕ) : ℝ)| = |β| * ((n + 1 : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_pos hpos]
      have hsmall : |β * ((n + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by
        rw [habs]; nlinarith
      have hnd := nd_small _ hsmall
      have := F_le_of_nd X (β * ((n + 1 : ℕ) : ℝ)) (|β| * ((n + 1 : ℕ) : ℝ))
        (by positivity) (by rw [hnd, habs])
      calc F X (β * ((n + 1 : ℕ) : ℝ)) ≤ 1 / (2 * (|β| * ((n + 1 : ℕ) : ℝ))) := this
        _ = 1 / (2 * |β|) * (1 / ((n : ℝ) + 1)) := by push_cast; field_simp
    refine le_trans (sum_le_sum hterm) ?_
    rw [← mul_sum]
    have hh : ∑ n ∈ range (X ^ 2), 1 / ((n : ℝ) + 1) = (harmonic (X ^ 2) : ℝ) := by
      simp [harmonic]
    rw [hh]
    have hlog := harmonic_le_one_add_log (X ^ 2)
    push_cast at hlog
    calc 1 / (2 * |β|) * (harmonic (X ^ 2) : ℝ) ≤ 1 / (2 * |β|) * (1 + Real.log ((X : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (1 + Real.log ((X : ℝ) ^ 2)) / (2 * |β|) := by ring
  have hX : (0 : ℝ) ≤ 2 * X + 1 := by positivity
  calc ‖fQ β X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X,
        F X (β * h * k) := h1
    _ ≤ (2 * X + 1) * ((4 * X + 2) * X + 4 * D * ∑ n ∈ range (X ^ 2),
        F X (β * ((n + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h2 hX
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hX
        have : (0 : ℝ) ≤ 4 * D := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum this]

end Weyl

#print axioms Weyl.small_beta
