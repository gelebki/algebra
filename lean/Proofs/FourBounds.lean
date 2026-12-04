import Proofs.FourError
import Proofs.NumSums

/-!
# Almost-all-4: explicit majorants for `|f_A(β)|⁴` and the arc weights

With `Y = a₂ − a₁ + 1` and `x = 4N/(Y·a₁²)`, the first-derivative bound gives
`‖f_A(m/N)‖⁴ ≤ Y⁴·min(1, x⁴/m⁴)` for `0 < |m|·a₂² ≤ N/2`. Summing:

* `∑_{|m|≤M} g(m) ≤ Y⁴·(6x + 5)`;
* on the core (`q ≤ Λ₀`), `∑_{|m|≤M} φ(q,m)·g(m) ≤ 2Y⁴(3x³ + 2)/L²`.
-/

namespace Weyl

open Finset

lemma norm_fA_le (a₁ a₂ : ℤ) (h : a₁ ≤ a₂ + 1) (α : ℝ) :
    ‖fA a₁ a₂ α‖ ≤ ((a₂ - a₁ + 1 : ℤ) : ℝ) := by
  unfold fA
  calc _ ≤ ∑ x ∈ Icc a₁ a₂, ‖e (α * (Q x : ℝ))‖ := norm_sum_le _ _
    _ = (Icc a₁ a₂).card := by simp [norm_e]
    _ = ((a₂ - a₁ + 1 : ℤ) : ℝ) := by
        rw [Int.card_Icc]
        have : ((a₂ + 1 - a₁).toNat : ℤ) = a₂ - a₁ + 1 := by omega
        exact_mod_cast this

/-- The majorant `g(m)` for `‖f_A(m/N)‖⁴`. -/
noncomputable def gA4 (a₁ a₂ : ℤ) (N : ℕ) (m : ℤ) : ℝ :=
  if m ≠ 0 ∧ (|m| : ℝ) * (a₂ : ℝ) ^ 2 ≤ N / 2 then
    ((a₂ - a₁ + 1 : ℤ) : ℝ) ^ 4 * min 1 ((4 * N / (((a₂ - a₁ + 1 : ℤ) : ℝ) * (a₁ : ℝ) ^ 2)) ^ 4 /
      (m : ℝ) ^ 4)
  else ((a₂ - a₁ + 1 : ℤ) : ℝ) ^ 4

lemma hg_gA4 (a₁ a₂ : ℤ) (N : ℕ) (hN : 0 < N) (h1 : 1 ≤ a₁) (h12 : a₁ ≤ a₂) (m : ℤ) :
    ‖fA a₁ a₂ ((m : ℝ) / N)‖ ^ 4 ≤ gA4 a₁ a₂ N m := by
  set Y : ℝ := ((a₂ - a₁ + 1 : ℤ) : ℝ)
  have hY : 1 ≤ Y := by simp only [Y]; exact_mod_cast (show (1 : ℤ) ≤ a₂ - a₁ + 1 by omega)
  have hA := norm_fA_le a₁ a₂ (by omega) ((m : ℝ) / N)
  have hA0 := norm_nonneg (fA a₁ a₂ ((m : ℝ) / N))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast h1
  unfold gA4
  split_ifs with hc
  · obtain ⟨hm0, hmN⟩ := hc
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have hβ0 : (m : ℝ) / N ≠ 0 := div_ne_zero hmr hNr.ne'
    have hβ : |(m : ℝ) / N| * (a₂ : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hNr, div_mul_eq_mul_div, div_le_iff₀ hNr]
      linarith
    have hfd := GQ_first_deriv a₁ a₂ h1 h12 ((m : ℝ) / N) hβ0 hβ
    rw [← fA_eq_GQ] at hfd
    have habs : 0 < |(m : ℝ)| := abs_pos.mpr hmr
    have heq : 4 / (|(m : ℝ) / N| * (a₁ : ℝ) ^ 2) = (4 * N / (Y * (a₁ : ℝ) ^ 2)) * Y / |(m : ℝ)| := by
      rw [abs_div, abs_of_pos hNr]; field_simp
    rw [heq] at hfd
    rcases le_total (4 * N / (Y * (a₁ : ℝ) ^ 2) / |(m : ℝ)|) 1 with hu | hu
    · rw [min_eq_right]
      · have : ‖fA a₁ a₂ ((m : ℝ) / N)‖ ^ 4 ≤ ((4 * N / (Y * (a₁ : ℝ) ^ 2)) * Y / |(m : ℝ)|) ^ 4 :=
          pow_le_pow_left₀ hA0 hfd 4
        refine le_trans this (le_of_eq ?_)
        rw [show (m : ℝ) ^ 4 = |(m : ℝ)| ^ 4 by rw [pow_abs]; exact (abs_of_nonneg (by positivity)).symm]
        field_simp
      · rw [show (m : ℝ) ^ 4 = |(m : ℝ)| ^ 4 by rw [pow_abs]; exact (abs_of_nonneg (by positivity)).symm,
          ← div_pow]
        exact pow_le_one₀ (by positivity) hu
    · have h1' : 1 ≤ (4 * N / (Y * (a₁ : ℝ) ^ 2)) ^ 4 / (m : ℝ) ^ 4 := by
        rw [show (m : ℝ) ^ 4 = |(m : ℝ)| ^ 4 by rw [pow_abs]; exact (abs_of_nonneg (by positivity)).symm,
          ← div_pow]
        exact one_le_pow₀ hu
      rw [min_eq_left h1', mul_one]
      exact pow_le_pow_left₀ hA0 hA 4
  · exact pow_le_pow_left₀ hA0 hA 4

lemma min_pow4_le (u : ℝ) (hu : 0 ≤ u) : min 1 (u ^ 4) ≤ min 1 (u ^ 2) := by
  rcases le_total u 1 with h | h
  · rw [min_eq_right (pow_le_one₀ hu h), min_eq_right (pow_le_one₀ hu h)]
    nlinarith [pow_le_one₀ hu h (n := 2), sq_nonneg u]
  · rw [min_eq_left (one_le_pow₀ h), min_eq_left (one_le_pow₀ h)]

/-- `∑_{|m|≤M} g(m) ≤ Y⁴·(6x + 5)` when `M·a₂² ≤ N/2`. -/
lemma sum_gA4_le (a₁ a₂ : ℤ) (N M : ℕ) (h1 : 1 ≤ a₁) (h12 : a₁ ≤ a₂)
    (hM : (M : ℝ) * (a₂ : ℝ) ^ 2 ≤ N / 2) :
    ∑ m ∈ Icc (-(M : ℤ)) M, gA4 a₁ a₂ N m ≤
      ((a₂ - a₁ + 1 : ℤ) : ℝ) ^ 4 * (6 * (4 * N / (((a₂ - a₁ + 1 : ℤ) : ℝ) * (a₁ : ℝ) ^ 2)) + 5) := by
  set Y : ℝ := ((a₂ - a₁ + 1 : ℤ) : ℝ)
  set x : ℝ := 4 * N / (Y * (a₁ : ℝ) ^ 2)
  have hY : 1 ≤ Y := by simp only [Y]; exact_mod_cast (show (1 : ℤ) ≤ a₂ - a₁ + 1 by omega)
  have hx : 0 ≤ x := by simp only [x]; positivity
  set h : ℕ → ℝ := fun k => if k = 0 then Y ^ 4 else Y ^ 4 * min 1 (x ^ 4 / (k : ℝ) ^ 4)
  have hgh : ∀ m ∈ Icc (-(M : ℤ)) M, gA4 a₁ a₂ N m = h m.natAbs := by
    intro m hm
    simp only [mem_Icc] at hm
    unfold gA4; simp only [h]
    by_cases hm0 : m = 0
    · subst hm0; simp [Y]
    · have hk : m.natAbs ≠ 0 := by omega
      rw [if_neg hk, if_pos]
      · congr 3
        rw [show ((m.natAbs : ℕ) : ℝ) ^ 4 = (m : ℝ) ^ 4 by
          rw [Nat.cast_natAbs, Int.cast_abs, pow_abs]; exact abs_of_nonneg (by positivity)]
      · refine ⟨hm0, le_trans ?_ hM⟩
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have : |m| ≤ M := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
  rw [sum_congr rfl hgh, sum_Icc_sym h M]
  have hk : ∀ k ∈ Icc 1 M, h k ≤ Y ^ 4 * min 1 (x ^ 2 / (k : ℝ) ^ 2) := by
    intro k hk
    have hk0 : k ≠ 0 := by simp only [mem_Icc] at hk; omega
    simp only [h, if_neg hk0]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have := min_pow4_le (x / k) (by positivity)
    calc min 1 (x ^ 4 / (k : ℝ) ^ 4) = min 1 ((x / k) ^ 4) := by congr 1; ring
      _ ≤ min 1 ((x / k) ^ 2) := this
      _ = min 1 (x ^ 2 / (k : ℝ) ^ 2) := by congr 1; ring
  have hs := sum_min_sq x hx M
  have : ∑ k ∈ Icc 1 M, h k ≤ Y ^ 4 * (3 * x + 2) := by
    calc ∑ k ∈ Icc 1 M, h k ≤ ∑ k ∈ Icc 1 M, Y ^ 4 * min 1 (x ^ 2 / (k : ℝ) ^ 2) := sum_le_sum hk
      _ = Y ^ 4 * ∑ k ∈ Icc 1 M, min 1 (x ^ 2 / (k : ℝ) ^ 2) := by rw [mul_sum]
      _ ≤ Y ^ 4 * (3 * x + 2) := mul_le_mul_of_nonneg_left hs (by positivity)
  simp only [h, if_pos rfl]
  nlinarith

/-- On the core (`q ≤ Λ₀`, `L ≥ 1`): `∑_{|m|≤M} φ(q,m)·g(m) ≤ 2Y⁴(3x³ + 2)/L²`. -/
lemma sum_phi_gA4_le (a₁ a₂ : ℤ) (N M Λ₀ L q : ℕ) (h1 : 1 ≤ a₁) (h12 : a₁ ≤ a₂)
    (hM : (M : ℝ) * (a₂ : ℝ) ^ 2 ≤ N / 2) (hL : 1 ≤ L) (hq : q ≤ Λ₀) :
    ∑ m ∈ Icc (-(M : ℤ)) M, phiW Λ₀ L q m * gA4 a₁ a₂ N m ≤
      2 * ((a₂ - a₁ + 1 : ℤ) : ℝ) ^ 4 *
        (3 * (4 * N / (((a₂ - a₁ + 1 : ℤ) : ℝ) * (a₁ : ℝ) ^ 2)) ^ 3 + 2) / (L : ℝ) ^ 2 := by
  set Y : ℝ := ((a₂ - a₁ + 1 : ℤ) : ℝ)
  set x : ℝ := 4 * N / (Y * (a₁ : ℝ) ^ 2)
  have hY : 1 ≤ Y := by simp only [Y]; exact_mod_cast (show (1 : ℤ) ≤ a₂ - a₁ + 1 by omega)
  have hx : 0 ≤ x := by simp only [x]; positivity
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set h : ℕ → ℝ := fun k => Y ^ 4 * min ((k : ℝ) ^ 2) (x ^ 4 / (k : ℝ) ^ 2) / (L : ℝ) ^ 2
  have hpt : ∀ m ∈ Icc (-(M : ℤ)) M, phiW Λ₀ L q m * gA4 a₁ a₂ N m ≤ h m.natAbs := by
    intro m hm
    simp only [mem_Icc] at hm
    have hmk : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    simp only [h, hmk]
    by_cases hm0 : m = 0
    · subst hm0
      have hL0 : |(0 : ℤ)| < (L : ℤ) := by rw [abs_zero]; exact_mod_cast (show 0 < L by omega)
      unfold phiW; rw [if_pos ⟨hq, hL0⟩]; simp
    · have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
      have hgA : gA4 a₁ a₂ N m = Y ^ 4 * min 1 (x ^ 4 / (m : ℝ) ^ 4) := by
        unfold gA4; rw [if_pos]
        refine ⟨hm0, le_trans ?_ hM⟩
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have : |m| ≤ M := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      rw [hgA]
      have hm4 : (m : ℝ) ^ 4 = (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
      unfold phiW
      split_ifs with hc
      · -- core: (m/L)²·Y⁴·min(1, x⁴/m⁴) = Y⁴·min(m², x⁴/m²)/L²
        have : ((m : ℝ) / L) ^ 2 * (Y ^ 4 * min 1 (x ^ 4 / (m : ℝ) ^ 4)) =
            Y ^ 4 * ((m : ℝ) ^ 2 * min 1 (x ^ 4 / (m : ℝ) ^ 4)) / (L : ℝ) ^ 2 := by ring
        rw [this]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_min_of_nonneg _ _ hm2.le, mul_one]
        apply min_le_min le_rfl (le_of_eq _)
        rw [hm4]; field_simp
      · -- |m| ≥ L
        have hmL : (L : ℝ) ≤ |(m : ℝ)| := by
          push Not at hc
          have := hc hq
          have : ((L : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at this; exact this
        have hL2 : (L : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [← sq_abs (m : ℝ)]; exact pow_le_pow_left₀ (by positivity) hmL 2
        rw [one_mul, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [le_div_iff₀ (by positivity)]
        rcases le_total 1 (x ^ 4 / (m : ℝ) ^ 4) with hc1 | hc1
        · rw [min_eq_left hc1, one_mul]
          apply le_min
          · exact hL2
          · rw [le_div_iff₀ hm2]
            have : (m : ℝ) ^ 4 ≤ x ^ 4 := by rwa [one_le_div (by positivity)] at hc1
            nlinarith [mul_le_mul_of_nonneg_left hL2 hm2.le]
        · rw [min_eq_right hc1]
          apply le_min
          · have : x ^ 4 / (m : ℝ) ^ 4 ≤ 1 := hc1
            nlinarith
          · rw [hm4, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hm2]
            nlinarith [mul_le_mul_of_nonneg_left hL2 (mul_nonneg (pow_nonneg hx 4) hm2.le)]
  calc _ ≤ ∑ m ∈ Icc (-(M : ℤ)) M, h m.natAbs := sum_le_sum hpt
    _ = h 0 + 2 * ∑ k ∈ Icc 1 M, h k := sum_Icc_sym h M
    _ ≤ 0 + 2 * (Y ^ 4 * (3 * x ^ 3 + 2) / (L : ℝ) ^ 2) := by
        apply add_le_add
        · simp [h]
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simp only [h]
          rw [← sum_div, ← mul_sum]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (sum_min_sq' x hx M) (by positivity)
    _ = _ := by ring

/-- **The weight sum on one denominator.** -/
lemma sum_W4_le (a₁ a₂ : ℤ) (N Lf Λ₀ L q : ℕ) (h1 : 1 ≤ a₁) (h12 : a₁ ≤ a₂)
    (hM : (Lf : ℝ) * (a₂ : ℝ) ^ 2 ≤ N / 2) (hL : 1 ≤ L) (E : ℝ) (s : ℕ → ℝ) (hs : 0 ≤ s q) :
    ∑ m ∈ Icc (-(Lf : ℤ)) Lf, W4 E s (gA4 a₁ a₂ N) Λ₀ L q m ≤
      8 * E ^ 4 * (2 * Lf + 1) + 8 * s q *
        (if q ≤ Λ₀ then 2 * ((a₂ - a₁ + 1 : ℤ) : ℝ) ^ 4 *
          (3 * (4 * N / (((a₂ - a₁ + 1 : ℤ) : ℝ) * (a₁ : ℝ) ^ 2)) ^ 3 + 2) / (L : ℝ) ^ 2
        else ((a₂ - a₁ + 1 : ℤ) : ℝ) ^ 4 * (6 * (4 * N / (((a₂ - a₁ + 1 : ℤ) : ℝ) * (a₁ : ℝ) ^ 2)) + 5)) := by
  unfold W4
  rw [sum_add_distrib, sum_const, Int.card_Icc, nsmul_eq_mul]
  have hc : (((Lf : ℤ) + 1 - -(Lf : ℤ)).toNat : ℝ) = 2 * Lf + 1 := by
    have : ((Lf : ℤ) + 1 - -(Lf : ℤ)).toNat = 2 * Lf + 1 := by omega
    rw [this]; push_cast; ring
  rw [hc]
  have e : ∑ m ∈ Icc (-(Lf : ℤ)) Lf, 8 * s q * phiW Λ₀ L q m * gA4 a₁ a₂ N m =
      8 * s q * ∑ m ∈ Icc (-(Lf : ℤ)) Lf, phiW Λ₀ L q m * gA4 a₁ a₂ N m := by
    rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
  rw [e]
  have h8 : 0 ≤ 8 * s q := by positivity
  split_ifs with hq
  · have := sum_phi_gA4_le a₁ a₂ N Lf Λ₀ L q h1 h12 hM hL hq
    nlinarith [mul_le_mul_of_nonneg_left this h8]
  · have hphi : ∀ m, phiW Λ₀ L q m = 1 := by
      intro m; unfold phiW; rw [if_neg (fun h => hq h.1)]
    simp only [hphi, one_mul]
    have := sum_gA4_le a₁ a₂ N Lf h1 h12 hM
    nlinarith [mul_le_mul_of_nonneg_left this h8]

end Weyl
