import Proofs.Assembly4

/-! # Assembly, step 5: the major-arc part of the error, explicitly -/

namespace Weyl

open Complex Finset

set_option maxRecDepth 100000

lemma c1_le (x : ℝ) (hx : 1 ≤ x) : (2 * x + 1) * ((4 * x + 2) * x) ≤ 18 * x ^ 3 := by
  have a1 : 2 * x + 1 ≤ 3 * x := by linarith
  have a2 : (4 * x + 2) * x ≤ 6 * x ^ 2 := by nlinarith
  calc _ ≤ (3 * x) * (6 * x ^ 2) := mul_le_mul a1 a2 (by positivity) (by positivity)
    _ = 18 * x ^ 3 := by ring

lemma c2_le (x q lx : ℝ) (hx : 1 ≤ x) (hq : 1 ≤ q) (hlx0 : 0 ≤ lx) (hlx : lx ≤ 100 * q) :
    (2 * x + 1) * (4 * q) * (1 + lx) / 2 ≤ 606 * x * q ^ 2 := by
  have a1 : 2 * x + 1 ≤ 3 * x := by linarith
  have a3 : 1 + lx ≤ 101 * q := by linarith
  calc (2 * x + 1) * (4 * q) * (1 + lx) / 2 ≤ (3 * x) * (4 * q) * (101 * q) / 2 := by
        gcongr
    _ = 606 * x * q ^ 2 := by ring

lemma tail_aux (q Lr Nr lx S G E F : ℝ) (hq : 10 ≤ q) (hNr : 0 < Nr) (hLr : 0 < Lr)
    (hr : Lr / Nr = q ^ 8 / (2 * (12 * q ^ 48) ^ 3)) (hlx0 : 0 ≤ lx) (hlx : lx ≤ 100 * q)
    (hS0 : 0 ≤ S) (hSG : S ≤ G) (hE0 : 0 ≤ E) (hE : E ≤ 100 * (q ^ 8) ^ 2) (hF0 : 0 ≤ F)
    (hF : F ≤ (q ^ 8) ^ 2) :
    2 ^ 10 / Nr * (S * (2 * Lr * (12 * q ^ 48) ^ 2 *
      (2 * ((2 * (12 * q ^ 48) + 1) * ((4 * (12 * q ^ 48) + 2) * (12 * q ^ 48))) ^ 2 +
        2 * ((2 * (12 * q ^ 48) + 1) * (4 * q) * (1 + lx) / 2) ^ 2 * (Nr / Lr) ^ 2)) +
      F * (2 * Lr) * E ^ 10) ≤ (2 ^ 57 * G + 2 ^ 80) * q ^ 332 := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  generalize hxd : 12 * q ^ 48 = x at hr ⊢
  have hx1 : 1 ≤ x := by rw [← hxd]; have := one_le_pow₀ hq1 (n := 48); linarith
  have hx0 : 0 < x := by linarith
  set c1 := (2 * x + 1) * ((4 * x + 2) * x)
  set c2 := (2 * x + 1) * (4 * q) * (1 + lx) / 2
  have hc1 := c1_le x hx1
  have hc2 := c2_le x q lx hx1 hq1 hlx0 hlx
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hLr' : Lr = q ^ 8 / (2 * x ^ 3) * Nr := by rw [← hr]; field_simp
  have hNL : Nr / Lr = 2 * x ^ 3 / q ^ 8 := by rw [hLr']; field_simp
  -- first part
  have e1 : 2 ^ 10 / Nr * (S * (2 * Lr * x ^ 2 * (2 * c1 ^ 2 + 2 * c2 ^ 2 * (Nr / Lr) ^ 2))) =
      S * (2 ^ 11 * x ^ 2 * (c1 ^ 2 * (q ^ 8 / x ^ 3) + 4 * c2 ^ 2 * (x ^ 3 / q ^ 8))) := by
    rw [hNL, hLr']; field_simp; ring
  have b1 : c1 ^ 2 * (q ^ 8 / x ^ 3) ≤ 324 * x ^ 3 * q ^ 8 := by
    calc c1 ^ 2 * (q ^ 8 / x ^ 3) ≤ (18 * x ^ 3) ^ 2 * (q ^ 8 / x ^ 3) := by gcongr
      _ = 324 * x ^ 3 * q ^ 8 := by field_simp; norm_num
  have b2 : 4 * c2 ^ 2 * (x ^ 3 / q ^ 8) ≤ 1468944 * x ^ 5 / q ^ 4 := by
    calc 4 * c2 ^ 2 * (x ^ 3 / q ^ 8) ≤ 4 * (606 * x * q ^ 2) ^ 2 * (x ^ 3 / q ^ 8) := by gcongr
      _ = 1468944 * x ^ 5 / q ^ 4 := by field_simp; norm_num
  have hmain : 2 ^ 11 * x ^ 2 * (c1 ^ 2 * (q ^ 8 / x ^ 3) + 4 * c2 ^ 2 * (x ^ 3 / q ^ 8)) ≤
      2 ^ 57 * q ^ 332 := by
    have h1 : 2 ^ 11 * x ^ 2 * (c1 ^ 2 * (q ^ 8 / x ^ 3) + 4 * c2 ^ 2 * (x ^ 3 / q ^ 8)) ≤
        2 ^ 11 * x ^ 2 * (324 * x ^ 3 * q ^ 8 + 1468944 * x ^ 5 / q ^ 4) := by gcongr
    have h2 : 2 ^ 11 * x ^ 2 * (324 * x ^ 3 * q ^ 8 + 1468944 * x ^ 5 / q ^ 4) =
        2 ^ 11 * 324 * 12 ^ 5 * q ^ 248 + 2 ^ 11 * 1468944 * 12 ^ 7 * q ^ 332 := by
      rw [← hxd]; field_simp
    have h3 : q ^ 248 ≤ q ^ 332 := pow_le_pow_right₀ hq1 (by norm_num)
    have h4 : (0 : ℝ) ≤ q ^ 332 := by positivity
    rw [h2] at h1
    generalize q ^ 248 = u at h1 h3
    generalize q ^ 332 = v at h1 h3 h4 ⊢
    norm_num at h1 ⊢
    linarith
  -- second part
  have e2 : 2 ^ 10 / Nr * (F * (2 * Lr) * E ^ 10) = 2 ^ 11 * F * (q ^ 8 / (2 * x ^ 3)) * E ^ 10 := by
    rw [hLr']; field_simp
  have hE10 : E ^ 10 ≤ (100 * (q ^ 8) ^ 2) ^ 10 := pow_le_pow_left₀ hE0 hE 10
  have hsec : 2 ^ 11 * F * (q ^ 8 / (2 * x ^ 3)) * E ^ 10 ≤ 2 ^ 80 * q ^ 332 := by
    have h1 : 2 ^ 11 * F * (q ^ 8 / (2 * x ^ 3)) * E ^ 10 ≤
        2 ^ 11 * (q ^ 8) ^ 2 * (q ^ 8 / (2 * x ^ 3)) * (100 * (q ^ 8) ^ 2) ^ 10 := by gcongr
    have h2 : 2 ^ 11 * (q ^ 8) ^ 2 * (q ^ 8 / (2 * x ^ 3)) * (100 * (q ^ 8) ^ 2) ^ 10 =
        2 ^ 10 * 100 ^ 10 / 1728 * q ^ 40 := by rw [← hxd]; field_simp; ring
    have h3 : q ^ 40 ≤ q ^ 332 := pow_le_pow_right₀ hq1 (by norm_num)
    have h0 : (0 : ℝ) ≤ q ^ 40 := by positivity
    rw [h2] at h1
    generalize q ^ 40 = u at h1 h3 h0
    generalize q ^ 332 = v at h1 h3 ⊢
    norm_num at h1 ⊢
    nlinarith
  rw [mul_add, e1, e2]
  have := mul_le_mul hSG hmain (by
    exact le_trans (by positivity) (le_refl (2 ^ 11 * x ^ 2 *
      (c1 ^ 2 * (q ^ 8 / x ^ 3) + 4 * c2 ^ 2 * (x ^ 3 / q ^ 8))))) (le_trans hS0 hSG)
  have h5 : S * (2 ^ 11 * x ^ 2 * (c1 ^ 2 * (q ^ 8 / x ^ 3) + 4 * c2 ^ 2 * (x ^ 3 / q ^ 8))) ≤
      G * (2 ^ 57 * q ^ 332) := this
  nlinarith

end Weyl

#print axioms Weyl.tail_aux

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
