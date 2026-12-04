import Proofs.FourErrFinal

/-!
# Almost-all-4: few zeros of `r₄` in the window `[t³⁰, t³⁰ + t³⁰/3)`
-/

set_option linter.mathlibStandardSet false

namespace Weyl

open Finset

set_option maxRecDepth 100000

/-- The singular integral is `≥ t⁶/640` in the window. -/
lemma J0_le (t : ℕ) (ht : 200 ≤ t) (n : ℕ) (hn : n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3)) :
    (t : ℝ) ^ 6 / 640 ≤
      (J4w ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) (L4 t) n).re := by
  rw [mem_Ico] at hn
  have hF := Fq4_pos t
  have ht1 : 1 ≤ t := by omega
  have p10 : t ≤ t ^ 10 := Nat.le_self_pow (by norm_num) t
  have hN : 0 < N4 t := by unfold N4; positivity
  have hL : 0 < L4 t := by unfold L4; positivity
  have hP : 100 ≤ 2 * t ^ 10 := by omega
  have hR : 10 * t ^ 8 ≤ 2 * t ^ 10 := by
    have e : t ^ 10 = t ^ 8 * t ^ 2 := by ring
    rw [e]
    have : 5 ≤ t ^ 2 := by nlinarith
    have := Nat.one_le_pow 8 t (by omega)
    nlinarith
  have e3 : (2 * t ^ 10) ^ 3 = 8 * t ^ 30 := by ring
  have hn1 : 7 * (2 * t ^ 10) ^ 3 ≤ 100 * n := by rw [e3]; omega
  have hn2 : 100 * n ≤ 18 * (2 * t ^ 10) ^ 3 := by rw [e3]; omega
  have hh : 200 * (4 * t ^ 27) ≤ (2 * t ^ 10) ^ 3 := by
    rw [e3]
    have e : t ^ 30 = t ^ 27 * t ^ 3 := by ring
    rw [e]
    have : 100 ≤ t ^ 3 := by have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) t; omega
    have := Nat.one_le_pow 27 t (by omega)
    nlinarith
  have hLh : 6 * L4 t * (4 * t ^ 27) ≤ N4 t := by
    unfold L4 N4
    have e : 6 * (t ^ 3 * Fq4 t) * (4 * t ^ 27) = 24 * (t ^ 30 * Fq4 t) := by ring
    have e' : 32 * t ^ 30 * Fq4 t = 32 * (t ^ 30 * Fq4 t) := by ring
    rw [e, e']; omega
  have h := J4w_lower_explicit (2 * t ^ 10) (t ^ 8) (N4 t) (L4 t) (4 * t ^ 27) n hN hL hP hR
    hn1 hn2 hh hLh
  rw [show 2 * t ^ 10 / 2 + 1 = t ^ 10 + 1 by omega] at h
  refine le_trans ?_ h
  have e1 : 4 * t ^ 27 / (2 * t ^ 10) ^ 2 = t ^ 7 := by
    rw [show (2 * t ^ 10) ^ 2 = 4 * t ^ 20 by ring, show 4 * t ^ 27 = 4 * t ^ 20 * t ^ 7 by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [e1]
  have h5 : t ^ 10 ≤ 5 * (2 * t ^ 10 / 10 + 1) := by omega
  have hX : (t : ℝ) ^ 33 ≤ 5 * (((t ^ 8) ^ 2 * (2 * t ^ 10 / 10 + 1) * t ^ 7 : ℕ) : ℝ) := by
    have : t ^ 33 ≤ 5 * ((t ^ 8) ^ 2 * (2 * t ^ 10 / 10 + 1) * t ^ 7) := by
      calc t ^ 33 = (t ^ 8) ^ 2 * t ^ 10 * t ^ 7 := by ring
        _ ≤ (t ^ 8) ^ 2 * (5 * (2 * t ^ 10 / 10 + 1)) * t ^ 7 := by gcongr
        _ = _ := by ring
    exact_mod_cast this
  generalize (((t ^ 8) ^ 2 * (2 * t ^ 10 / 10 + 1) * t ^ 7 : ℕ) : ℝ) = X at hX ⊢
  unfold N4 L4
  have hFr : (1 : ℝ) ≤ Fq4 t := by exact_mod_cast hF
  push_cast
  generalize ((Fq4 t : ℕ) : ℝ) = F at hFr ⊢
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have e : (t : ℝ) ^ 3 * F / (4 * (32 * (t : ℝ) ^ 30 * F)) * X = X / (128 * (t : ℝ) ^ 27) := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have e2 : (t : ℝ) ^ 6 / 640 * (128 * (t : ℝ) ^ 27) = (t : ℝ) ^ 33 / 5 := by ring
  rw [e2]; linarith

/-- The main-term error is `≤ t³·E(t)/4`. -/
lemma errM_le (t : ℕ) (ht : 200 ≤ t) (n : ℕ) :
    ‖Rw4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t) n -
      SS4 t n * J4w ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) (L4 t) n‖ ≤
      (t : ℝ) ^ 3 * Eapx t / 4 := by
  have hF := Fq4_pos t
  have ht1 : 1 ≤ t := by omega
  have hN : 0 < N4 t := by unfold N4; positivity
  have hL : 0 < L4 t := by unfold L4; positivity
  have hdiv : ∀ q, 1 ≤ q → q ≤ t → q ∣ N4 t := by
    intro q h1 hq
    have : t ≤ 12 * t ^ 14 := by have := Nat.le_self_pow (show 14 ≠ 0 by norm_num) t; omega
    unfold N4; exact Dvd.dvd.mul_left (Fq4_dvd t q h1 (by omega)) _
  have hLA : (12 * t * L4 t : ℝ) * (((2 * t ^ 10 : ℕ) : ℤ) : ℝ) ^ 2 ≤ N4 t := by
    have : 12 * t * L4 t * (2 * t ^ 10) ^ 2 ≤ N4 t := by
      unfold L4 N4
      have e : 12 * t * (t ^ 3 * Fq4 t) * (2 * t ^ 10) ^ 2 = 48 * t ^ 24 * Fq4 t := by ring
      rw [e]
      have h1 : 48 * t ^ 24 ≤ 32 * t ^ 30 := by
        have e : t ^ 30 = t ^ 24 * t ^ 6 := by ring
        have : 2 ≤ t ^ 6 := by have := Nat.le_self_pow (show 6 ≠ 0 by norm_num) t; omega
        rw [e]
        have := Nat.mul_le_mul_left (t ^ 24) this
        omega
      exact Nat.mul_le_mul_right _ h1
    exact_mod_cast this
  have hLB : (12 * t * L4 t : ℝ) * ((t ^ 8 : ℕ) : ℝ) ^ 2 ≤ N4 t := by
    have : 12 * t * L4 t * (t ^ 8) ^ 2 ≤ N4 t := by
      unfold L4 N4
      have e : 12 * t * (t ^ 3 * Fq4 t) * (t ^ 8) ^ 2 = 12 * t ^ 20 * Fq4 t := by ring
      rw [e]
      have : t ^ 20 ≤ t ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  have h := Rw4_main_SS4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t) n
    hN hL (by exact_mod_cast (show 1 ≤ t ^ 10 + 1 by omega))
    (by exact_mod_cast (show t ^ 10 + 1 ≤ 2 * t ^ 10 + 1 by omega)) hdiv hLA hLB
  refine le_trans h ?_
  have eY : ((((2 * t ^ 10 : ℕ) : ℤ) - ((t ^ 10 + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (t : ℝ) ^ 10 := by
    push_cast; ring
  rw [eY]
  have hE0 : 0 ≤ Eapx t := by
    unfold Eapx
    have := Real.log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast ht1)
    have := Cs_pos
    positivity
  have hcard : ((Fr t).card : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast Fr_card t
  have hLN : 2 * ((L4 t : ℕ) : ℝ) / (N4 t : ℕ) = 1 / (16 * (t : ℝ) ^ 27) := by
    unfold L4 N4
    have hFr : (0 : ℝ) < Fq4 t := by exact_mod_cast hF
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    push_cast
    field_simp; ring
  rw [hLN]
  push_cast
  generalize Eapx t = E at hE0
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have h8 : (t : ℝ) ^ 8 ≤ (t : ℝ) ^ 10 := pow_le_pow_right₀ ht0 (by norm_num)
  have hA : 0 ≤ 1 / (16 * (t : ℝ) ^ 27) * (2 * (t : ℝ) ^ 10 * (t : ℝ) ^ 8 * ((t : ℝ) ^ 10 + (t : ℝ) ^ 8) * E) := by
    positivity
  calc ((Fr t).card : ℝ) * (1 / (16 * (t : ℝ) ^ 27)) *
        (2 * (t : ℝ) ^ 10 * (t : ℝ) ^ 8 * ((t : ℝ) ^ 10 + (t : ℝ) ^ 8) * E)
      ≤ (t : ℝ) ^ 2 * (1 / (16 * (t : ℝ) ^ 27)) *
        (2 * (t : ℝ) ^ 10 * (t : ℝ) ^ 8 * ((t : ℝ) ^ 10 + (t : ℝ) ^ 8) * E) := by
        rw [mul_assoc, mul_assoc (((t : ℝ)) ^ 2)]
        exact mul_le_mul_of_nonneg_right hcard hA
    _ ≤ (t : ℝ) ^ 2 * (1 / (16 * (t : ℝ) ^ 27)) *
        (2 * (t : ℝ) ^ 10 * (t : ℝ) ^ 8 * ((t : ℝ) ^ 10 + (t : ℝ) ^ 10) * E) := by gcongr
    _ = (t : ℝ) ^ 3 * E / 4 := by
        have : (0 : ℝ) < t := by linarith
        field_simp; ring

/-- The decomposition `r₄ = R_w + E` in the window. -/
lemma dec_ok (t : ℕ) (ht : 200 ≤ t) (n : ℕ) (hn : n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3)) :
    (r4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (n : ℤ) : ℂ) =
      Rw4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t) n +
        Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t) n := by
  rw [mem_Ico] at hn
  have hF := Fq4_pos t
  have h30 : t ^ 30 + t ^ 30 / 3 ≤ N4 t := by
    unfold N4
    have : 32 * t ^ 30 * 1 ≤ 32 * t ^ 30 * Fq4 t := Nat.mul_le_mul_left _ hF
    omega
  have hN' : 2 * ((2 * t ^ 10 : ℕ) : ℤ) ^ 3 + 2 * ((t ^ 8 : ℕ) : ℤ) ^ 3 < ((N4 t : ℕ) : ℤ) := by
    have : 2 * (2 * t ^ 10) ^ 3 + 2 * (t ^ 8) ^ 3 < N4 t := by
      unfold N4
      have e : 2 * (2 * t ^ 10) ^ 3 + 2 * (t ^ 8) ^ 3 = 16 * t ^ 30 + 2 * t ^ 24 := by ring
      rw [e]
      have : t ^ 24 ≤ t ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 1 ≤ t ^ 30 := Nat.one_le_pow 30 t (by omega)
      have : 32 * t ^ 30 * 1 ≤ 32 * t ^ 30 * Fq4 t := Nat.mul_le_mul_left _ hF
      omega
    exact_mod_cast this
  exact r4_eq_Ew4 _ _ (t ^ 8) (N4 t) t (L4 t) n (by exact_mod_cast (show 1 ≤ t ^ 10 + 1 by omega))
    hN' (by omega)

set_option maxHeartbeats 2000000 in
/-- **Few zeros of `r₄` in a window.** -/
theorem window_four (ε : ℝ) (hε : 0 < ε) : ∃ t0 : ℕ, ∀ t ≥ t0,
    (#{n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3) |
      r4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) ((n : ℕ) : ℤ) = 0} : ℝ) ≤
      ε * (t : ℝ) ^ 30 := by
  obtain ⟨Q₁, hQ₁⟩ := tail4_small (ε / 16) (by positivity)
  set Q₂ := max Q₁ 3 with hQ₂
  have hT1 : ∀ P, Tl4 Q₂ P ≤ ε / 16 := fun P => le_trans
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (le_max_left _ _))
      fun q _ _ => g4_nonneg q) (hQ₁ P)
  set c : ℝ := 1 / (6 * (m0 Q₂ : ℝ) ^ 3) with hc
  have hc0 : 0 < c := by have := m0_pos Q₂; positivity
  obtain ⟨k₁, hk₁⟩ := tail4_small (ε * c ^ 2 / 64) (by positivity)
  set k := max k₁ 1 with hk
  have hT2 : ∀ P, Tl4 k P ≤ ε * c ^ 2 / 64 := fun P => le_trans
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (le_max_left _ _))
      fun q _ _ => g4_nonneg q) (hk₁ P)
  obtain ⟨M, hM⟩ := err_final
  obtain ⟨cX, hcX⟩ := Eapx_bd
  set X : ℝ := max 1 (max (1280 * cX / c) (max (4 * (2 + 8 / c ^ 2) / ε)
    (4 * M * 5120 ^ 2 / (c ^ 2 * ε)))) with hX
  obtain ⟨t1, ht1⟩ := exists_nat_gt (X ^ 600)
  refine ⟨max (max 200 t1) (k * Q₂.factorial ^ k), fun t ht => ?_⟩
  have ht200 : 200 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htt1 : t1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htk : k * Q₂.factorial ^ k ≤ t := le_trans (le_max_right _ _) ht
  have hX1 : 1 ≤ X := le_max_left _ _
  have hw1' := ww_one t (by omega)
  have hXw : X ≤ ww t := by
    have h1 : X ^ 600 ≤ ww t ^ 600 := by
      rw [ww_pow]; have : (t1 : ℝ) ≤ t := by exact_mod_cast htt1
      linarith
    exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) (by norm_num)).mp h1
  have hXa : 1280 * cX / c ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXb : 4 * (2 + 8 / c ^ 2) / ε ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hXc : 4 * M * 5120 ^ 2 / (c ^ 2 * ε) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hu : (t : ℝ) = ww t ^ 600 := (ww_pow t).symm
  have hcXb := hcX t (by omega)
  have hEw := hM t ht200
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  -- the window
  set J0 : ℝ := (t : ℝ) ^ 6 / 640 with hJ0
  have hJ0p : 0 < J0 := by positivity
  have hErrM : (t : ℝ) ^ 3 * Eapx t / 4 ≤ c / 8 * J0 := by
    have hcX0 : 0 ≤ cX := Bd.c_nonneg (by linarith) hcXb
    have hE := hcXb.2
    rw [hJ0, hu]
    generalize ww t = w at hw1' hXw hE
    have hw0 : 0 ≤ w := by linarith
    have a1 : 1280 * cX ≤ c * w := by
      have := le_trans hXa hXw
      rw [div_le_iff₀ hc0] at this; linarith
    have a2 : w ^ 2266 ≤ w ^ 3599 := pow_le_pow_right₀ hw1' (by norm_num)
    have a3 : 1280 * cX * w ^ 2266 ≤ c * w * w ^ 3599 :=
      mul_le_mul a1 a2 (by positivity) (by positivity)
    have a4 : (w ^ 600) ^ 3 * Eapx t / 4 ≤ (w ^ 600) ^ 3 * (cX * w ^ 466) / 4 := by gcongr
    calc (w ^ 600) ^ 3 * Eapx t / 4 ≤ (w ^ 600) ^ 3 * (cX * w ^ 466) / 4 := a4
      _ = 1280 * cX * w ^ 2266 / 5120 := by ring
      _ ≤ c * w * w ^ 3599 / 5120 := by linarith
      _ = c / 8 * ((w ^ 600) ^ 6 / 640) := by ring
  have hwinN : t ^ 30 + t ^ 30 / 3 ≤ N4 t := by
    unfold N4
    have : 32 * t ^ 30 * 1 ≤ 32 * t ^ 30 * Fq4 t := Nat.mul_le_mul_left _ (Fq4_pos t)
    omega
  have hwin := window_bad ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t)
    (t ^ 30) (t ^ 30 / 3) hwinN c J0 (c / 8 * J0) hc0 hJ0p (fun n hn => J0_le t ht200 n hn)
    (fun n _ => le_trans (errM_le t ht200 n) hErrM) le_rfl (fun n hn => dec_ok t ht200 n hn)
  -- the singular series
  have hkP : k ≤ t / Q₂.factorial ^ k := by
    rw [Nat.le_div_iff_mul_le (pow_pos (Nat.factorial_pos _) k)]; exact htk
  have hH : 1 ≤ t ^ 30 / 3 := by
    have : 3 ≤ t ^ 30 := le_trans (by omega) (Nat.le_self_pow (show 30 ≠ 0 by norm_num) t)
    omega
  have hS := SS4_most_uniform t Q₂ k (t ^ 30) (t ^ 30 / 3) (le_max_right _ _)
    (lt_of_lt_of_le one_pos (le_max_right _ _)) hH hkP
  rw [← hc] at hS
  -- bounds
  have hHr : ((t ^ 30 / 3 : ℕ) : ℝ) ≤ (t : ℝ) ^ 30 := by
    have : t ^ 30 / 3 ≤ t ^ 30 := Nat.div_le_self _ _
    exact_mod_cast this
  have hH0 : (0 : ℝ) ≤ ((t ^ 30 / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h30 : (0 : ℝ) ≤ (t : ℝ) ^ 30 := by positivity
  have s1 : ((t ^ 30 / 3 : ℕ) : ℝ) * Tl4 Q₂ t ≤ (t : ℝ) ^ 30 * (ε / 16) :=
    le_trans (mul_le_mul_of_nonneg_left (hT1 t) hH0)
      (mul_le_mul_of_nonneg_right hHr (by positivity))
  have s2 : ((t ^ 30 / 3 : ℕ) : ℝ) * Tl4 k t ≤ (t : ℝ) ^ 30 * (ε * c ^ 2 / 64) :=
    le_trans (mul_le_mul_of_nonneg_left (hT2 t) hH0)
      (mul_le_mul_of_nonneg_right hHr (by positivity))
  have hc2 : 0 < c ^ 2 := by positivity
  have s3 : 16 / c ^ 2 * (((t ^ 30 / 3 : ℕ) : ℝ) * Tl4 k t + (t : ℝ) ^ 6 / 2) ≤
      ε / 4 * (t : ℝ) ^ 30 + 8 / c ^ 2 * (t : ℝ) ^ 6 := by
    have := mul_le_mul_of_nonneg_left (add_le_add s2 (le_refl ((t : ℝ) ^ 6 / 2)))
      (show (0 : ℝ) ≤ 16 / c ^ 2 by positivity)
    refine le_trans this (le_of_eq ?_)
    field_simp; ring
  have hsmall : (2 + 8 / c ^ 2) * (t : ℝ) ^ 6 ≤ ε / 4 * (t : ℝ) ^ 30 := by
    have b1 : 4 * (2 + 8 / c ^ 2) ≤ ε * ww t := by
      have := le_trans hXb hXw
      rw [div_le_iff₀ hε] at this; linarith
    have b2 : ww t ≤ (t : ℝ) ^ 24 := by
      have e : (t : ℝ) ^ 24 = ww t ^ 14400 := by rw [hu]; ring
      rw [e]; exact le_self_pow₀ hw1' (by norm_num)
    have b3 : 4 * (2 + 8 / c ^ 2) ≤ ε * (t : ℝ) ^ 24 :=
      le_trans b1 (mul_le_mul_of_nonneg_left b2 hε.le)
    have e : (t : ℝ) ^ 30 = (t : ℝ) ^ 24 * (t : ℝ) ^ 6 := by ring
    rw [e]
    have : (0 : ℝ) ≤ (t : ℝ) ^ 6 := by positivity
    have h4 := mul_le_mul_of_nonneg_right b3 this
    have e2 : ε / 4 * ((t : ℝ) ^ 24 * (t : ℝ) ^ 6) = ε * (t : ℝ) ^ 24 * (t : ℝ) ^ 6 / 4 := by ring
    rw [e2]; linarith
  have hM0 : 0 ≤ M := by
    have hS0 : 0 ≤ ∑ n ∈ range (N4 t), ‖Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8)
        (N4 t) t (L4 t) n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have h1 := le_trans hS0 hEw
    generalize ww t = w at h1 hw1'
    have : 0 < w ^ 25104 := by positivity
    generalize w ^ 25104 = p at h1 this
    exact (mul_nonneg_iff_of_pos_right this).mp h1
  have hErr : (∑ n ∈ range (N4 t), ‖Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8)
      (N4 t) t (L4 t) n‖ ^ 2) / (c * J0 / 8) ^ 2 ≤ ε / 4 * (t : ℝ) ^ 30 := by
    have hpos : 0 < (c * J0 / 8) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    refine le_trans hEw ?_
    rw [hJ0, hu]
    generalize ww t = w at hw1' hXw
    have hw0 : 0 ≤ w := by linarith
    have hS0 : 0 ≤ ∑ n ∈ range (N4 t), ‖Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8)
        (N4 t) t (L4 t) n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have a1 : 4 * M * 5120 ^ 2 ≤ c ^ 2 * ε * w := by
      have := le_trans hXc hXw
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have a2 : w ^ 25104 ≤ w ^ 25199 := pow_le_pow_right₀ hw1' (by norm_num)
    have a3 : M * w ^ 25104 ≤ M * w ^ 25199 := mul_le_mul_of_nonneg_left a2 hM0
    have a4 : 4 * M * 5120 ^ 2 * w ^ 25199 ≤ c ^ 2 * ε * w * w ^ 25199 :=
      mul_le_mul_of_nonneg_right a1 (by positivity)
    calc M * w ^ 25104 ≤ M * w ^ 25199 := a3
      _ = 4 * M * 5120 ^ 2 * w ^ 25199 / (4 * 5120 ^ 2) := by ring
      _ ≤ c ^ 2 * ε * w * w ^ 25199 / (4 * 5120 ^ 2) := by linarith
      _ = ε / 4 * (w ^ 600) ^ 30 * (c * ((w ^ 600) ^ 6 / 640) / 8) ^ 2 := by ring
  have hS' : (#{n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3) | ‖SS4 t n‖ < c / 4} : ℝ) ≤
      ε / 2 * (t : ℝ) ^ 30 + (2 + 8 / c ^ 2) * (t : ℝ) ^ 6 := by
    refine le_trans hS ?_
    linarith
  linarith

end Weyl

#print axioms Weyl.J0_le
#print axioms Weyl.errM_le
#print axioms Weyl.dec_ok
#print axioms Weyl.window_four
