import Proofs.FourWinFinal

/-!
# Almost-all-4 with a power saving, given a pointwise singular-series lower bound

`window_four` loses every fixed power because the singular series is only controlled in mean
square, with a cutoff-dependent local-density constant. Here that step is replaced by a
**hypothesis**: in each window, `‖SS4 t n‖ ≥ C₀ · w^{-k}` for every `n`, with `w = t^{1/600}` and a
fixed `k ≤ 40`. (On paper this holds for every fixed `k ≥ 1`, using Deligne's bound for the cubic
threefold `Σ (xᵢ³ − xᵢ) = 6n`; see `research/almost4/E4_power.md`. That input is **not** formalised.)

Under the hypothesis, the number of `n` in `[t³⁰, t³⁰ + t³⁰/3)` with no representation
`n = Q(x₁) + Q(x₂) + Q(y₁) + Q(y₂)` is `≤ C · w^{17904 + 2k}`. The window has about
`w^{18000}` elements, so this is a power saving of `w^{96 − 2k}`.
-/

set_option linter.mathlibStandardSet false

namespace Weyl

open Finset

set_option maxRecDepth 100000

theorem window_power (k : ℕ) (hk : k ≤ 40) (C₀ : ℝ) (hC : 0 < C₀) (t₀ : ℕ)
    (hSS : ∀ t ≥ t₀, ∀ n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3), C₀ ≤ ‖SS4 t n‖ * ww t ^ k) :
    ∃ C : ℝ, ∃ t₁ : ℕ, ∀ t ≥ t₁,
      (#{n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3) |
        r4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) ((n : ℕ) : ℤ) = 0} : ℝ) ≤
        C * ww t ^ (17904 + 2 * k) := by
  obtain ⟨M, hM⟩ := err_final
  obtain ⟨cX, hcX⟩ := Eapx_bd
  set X : ℝ := max 1 (2560 * cX / C₀) with hX
  obtain ⟨t1, ht1⟩ := exists_nat_gt (X ^ 600)
  refine ⟨max M 0 * 64 * 640 ^ 2 / (4 * C₀ ^ 2), max (max 200 t1) t₀, fun t ht => ?_⟩
  have ht200 : 200 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htt1 : t1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htt0 : t₀ ≤ t := le_trans (le_max_right _ _) ht
  have hX1 : 1 ≤ X := le_max_left _ _
  have hw1 := ww_one t (by omega)
  have hXw : X ≤ ww t := by
    have h1 : X ^ 600 ≤ ww t ^ 600 := by
      rw [ww_pow]; have : (t1 : ℝ) ≤ t := by exact_mod_cast htt1
      linarith
    exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) (by norm_num)).mp h1
  have hu : (t : ℝ) = ww t ^ 600 := (ww_pow t).symm
  have hcXb := hcX t (by omega)
  have hEw := hM t ht200
  set w := ww t with hwdef
  have hw0 : 0 < w := by linarith
  have hwk : 0 < w ^ k := by positivity
  set c : ℝ := 2 * C₀ / w ^ k with hc
  have hc0 : 0 < c := by positivity
  set J0 : ℝ := (t : ℝ) ^ 6 / 640 with hJ0
  have hJ0p : 0 < J0 := by have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
                           positivity
  -- the main-term error is at most c/8 · J0
  have hErrM : (t : ℝ) ^ 3 * Eapx t / 4 ≤ c / 8 * J0 := by
    have hcX0 : 0 ≤ cX := Bd.c_nonneg (by linarith) hcXb
    have hE := hcXb.2
    rw [hJ0, hu, hc]
    have a1 : 2560 * cX ≤ C₀ * w := by
      have := le_trans (le_max_right _ _ : 2560 * cX / C₀ ≤ X) hXw
      rw [div_le_iff₀ hC] at this; linarith
    have a2 : w ^ 2266 * w ^ k ≤ w ^ 3599 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hw1 (by omega)
    have a4 : (w ^ 600) ^ 3 * Eapx t / 4 ≤ (w ^ 600) ^ 3 * (cX * w ^ 466) / 4 := by gcongr
    rw [show 2 * C₀ / w ^ k / 8 * ((w ^ 600) ^ 6 / 640) = C₀ * w ^ 3600 / (2560 * w ^ k) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    have e1 : (w ^ 600) ^ 3 * (cX * w ^ 466) / 4 * (2560 * w ^ k) = 2560 * cX * (w ^ 2266 * w ^ k) / 4 := by
      ring
    have e2 : C₀ * w * w ^ 3599 = C₀ * w ^ 3600 := by ring
    have b1 := mul_le_mul a1 a2 (by positivity) (by positivity)
    rw [e2] at b1
    have b2 : (w ^ 600) ^ 3 * Eapx t / 4 * (2560 * w ^ k) ≤
        (w ^ 600) ^ 3 * (cX * w ^ 466) / 4 * (2560 * w ^ k) :=
      mul_le_mul_of_nonneg_right a4 (by positivity)
    rw [e1] at b2
    have b3 : (0 : ℝ) ≤ C₀ * w ^ 3600 := by positivity
    generalize C₀ * w ^ 3600 = Z at b1 b3 ⊢
    generalize 2560 * cX * (w ^ 2266 * w ^ k) = Y at b1 b2
    generalize (w ^ 600) ^ 3 * Eapx t / 4 * (2560 * w ^ k) = V at b2 ⊢
    linarith
  have hwinN : t ^ 30 + t ^ 30 / 3 ≤ N4 t := by
    unfold N4
    have : 32 * t ^ 30 * 1 ≤ 32 * t ^ 30 * Fq4 t := Nat.mul_le_mul_left _ (Fq4_pos t)
    omega
  have hwin := window_bad ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t)
    (t ^ 30) (t ^ 30 / 3) hwinN c J0 (c / 8 * J0) hc0 hJ0p (fun n hn => J0_le t ht200 n hn)
    (fun n _ => le_trans (errM_le t ht200 n) hErrM) le_rfl (fun n hn => dec_ok t ht200 n hn)
  -- no n in the window has a small singular series
  have hS0 : (Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3)).filter (fun n => ‖SS4 t n‖ < c / 4) = ∅ := by
    rw [filter_eq_empty_iff]
    intro n hn hlt
    have h := hSS t htt0 n hn
    have h1 : C₀ / w ^ k ≤ ‖SS4 t n‖ := by rw [div_le_iff₀ hwk]; exact h
    have h2 : c / 4 < C₀ / w ^ k := by
      rw [hc, show 2 * C₀ / w ^ k / 4 = C₀ / w ^ k / 2 by ring]
      have : 0 < C₀ / w ^ k := by positivity
      linarith
    linarith
  rw [hS0, card_empty, Nat.cast_zero, zero_add] at hwin
  refine le_trans hwin ?_
  -- the error term
  have hsum0 : 0 ≤ ∑ n ∈ range (N4 t), ‖Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8)
      (N4 t) t (L4 t) n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hpos : 0 < (c * J0 / 8) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hE' : ∑ n ∈ range (N4 t), ‖Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8)
      (N4 t) t (L4 t) n‖ ^ 2 ≤ max M 0 * w ^ 25104 :=
    le_trans hEw (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine le_trans hE' (le_of_eq ?_)
  rw [hc, hJ0, hu]
  field_simp
  ring

end Weyl

#print axioms Weyl.window_power
