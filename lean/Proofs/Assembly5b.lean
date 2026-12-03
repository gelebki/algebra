import Proofs.Assembly5

/-! # Assembly, step 5b: the mean square of the error term -/

set_option linter.mathlibStandardSet false

namespace Weyl

open Complex Finset

set_option maxRecDepth 100000

set_option maxHeartbeats 1000000 in
/-- **Mean square of the error term**, explicitly. -/
theorem Ew_total (Q : ℕ) (hQ : 10 ≤ Q)
    (hτ : ∀ n, 1 ≤ n → n ≤ 6912 * Q ^ 144 → n.divisors.card ≤ Q) :
    ∑ n ∈ range (NN Q), ‖Ew (XX Q) (NN Q) (PP Q) (LL Q) n‖ ^ 2 ≤
      2 ^ 38 * (Q : ℝ) ^ 335 + (2 ^ 57 * ∑' q, gq q + 2 ^ 80) * (Q : ℝ) ^ 332 := by
  have hNpos : 0 < NN Q := by have := hN5' Q hQ; omega
  have hLpos : 0 < LL Q := by unfold LL; have := Nat.factorial_pos (PP Q); unfold PP at *; positivity
  have hP0 : 0 < PP Q := by unfold PP; positivity
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX3 : XX Q ^ 2 ≤ 6912 * Q ^ 144 := by
    unfold XX
    have : Q ^ 96 ≤ Q ^ 144 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith
  have hD : ∀ n ∈ range (XX Q ^ 2), ((n + 1).divisors.card : ℝ) ≤ (Q : ℝ) := by
    intro n hn
    have := hτ (n + 1) (by omega) (by have := mem_range.mp hn; omega)
    exact_mod_cast this
  rw [Ew_parseval _ _ _ _ hNpos]
  refine le_trans (Ew_bound (XX Q) (NN Q) (PP Q) (LL Q) (KK Q) (hN5' Q hQ) (hdiv' Q hQ)
    (hsep' Q hQ) (hKL' Q hQ) hP0 (hPK' Q hQ) hLpos (hLX' Q hQ) (Q : ℝ) (by positivity) hD) ?_
  -- minor arcs
  have hm1 : Real.sqrt (Bminor (XX Q) (PP Q) (KK Q) Q) ≤ 12288 * (Q : ℝ) ^ 93 := by
    calc _ ≤ Real.sqrt ((12288 * (Q : ℝ) ^ 93) ^ 2) := Real.sqrt_le_sqrt (Bminor_le Q hQ)
      _ = 12288 * (Q : ℝ) ^ 93 := Real.sqrt_sq (by positivity)
  have hJ := J4_le Q hQ hτ
  have hminor : Real.sqrt (Bminor (XX Q) (PP Q) (KK Q) Q) * (J4 (XX Q) : ℝ) ≤
      2 ^ 38 * (Q : ℝ) ^ 335 := by
    calc _ ≤ (12288 * (Q : ℝ) ^ 93) * (16422912 * (Q : ℝ) ^ 242) :=
          mul_le_mul hm1 hJ (by positivity) (by positivity)
      _ = 201804742656 * (Q : ℝ) ^ 335 := by ring
      _ ≤ 2 ^ 38 * (Q : ℝ) ^ 335 := by gcongr; norm_num
  -- major arcs
  have hX : ((XX Q : ℕ) : ℝ) = 12 * (Q : ℝ) ^ 48 := by unfold XX; push_cast; rfl
  have hlx := logX2_le Q hQ
  have hlx0 : 0 ≤ Real.log (((XX Q : ℕ) : ℝ) ^ 2) := Real.log_nonneg (by
    rw [hX]; have := one_le_pow₀ (show (1 : ℝ) ≤ Q by linarith) (n := 48); nlinarith)
  have hE := errB_le Q hQ
  have hE0 : 0 ≤ errB (XX Q) (NN Q) (PP Q) (LL Q) := by unfold errB; have := Real.pi_pos; positivity
  have hFr : ((Fr (PP Q)).card : ℝ) ≤ ((Q : ℝ) ^ 8) ^ 2 := by
    have := Fr_card (PP Q); unfold PP at this ⊢; exact_mod_cast this
  have hS0 : 0 ≤ ∑ p ∈ Fr (PP Q), ‖Scomp p.1 p.2‖ ^ 10 := sum_nonneg fun _ _ => by positivity
  have hmajor := tail_aux (Q : ℝ) (LL Q : ℕ) (NN Q : ℕ) (Real.log (((XX Q : ℕ) : ℝ) ^ 2))
    (∑ p ∈ Fr (PP Q), ‖Scomp p.1 p.2‖ ^ 10) (∑' q, gq q) (errB (XX Q) (NN Q) (PP Q) (LL Q))
    ((Fr (PP Q)).card : ℝ) hq (by exact_mod_cast hNpos) (by exact_mod_cast hLpos)
    (LN_ratio Q hQ) hlx0 hlx hS0 (S10_sum _) hE0 hE (by positivity) hFr
  have hBm : Bm (XX Q) (NN Q) (LL Q) (Q : ℝ) = 2 * ((LL Q : ℕ) : ℝ) * (12 * (Q : ℝ) ^ 48) ^ 2 *
      (2 * ((2 * (12 * (Q : ℝ) ^ 48) + 1) * ((4 * (12 * (Q : ℝ) ^ 48) + 2) *
        (12 * (Q : ℝ) ^ 48))) ^ 2 + 2 * ((2 * (12 * (Q : ℝ) ^ 48) + 1) * (4 * (Q : ℝ)) *
          (1 + Real.log (((XX Q : ℕ) : ℝ) ^ 2)) / 2) ^ 2 *
          (((NN Q : ℕ) : ℝ) / ((LL Q : ℕ) : ℝ)) ^ 2) := by
    unfold Bm; rw [hX]
  rw [hBm]
  linarith

end Weyl

#print axioms Weyl.Ew_total
