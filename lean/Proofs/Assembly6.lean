import Proofs.Assembly5b

/-! # Assembly, step 6: few zeros of `r₅` in the window `[20t¹⁴⁴, 280t¹⁴⁴)` -/

set_option linter.mathlibStandardSet false

namespace Weyl

open Complex Finset

set_option maxRecDepth 100000

lemma Tl_mono (Q₁ Q₂ P : ℕ) (h : Q₁ ≤ Q₂) : Tl Q₂ P ≤ ∑ q ∈ Ioc Q₁ P, gq q :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left h) (fun q _ _ => gq_nonneg q)

/-- The window conditions, for `t ≥ 10`. -/
lemma window_ok (t : ℕ) (ht : 10 ≤ t) (n : ℕ) (hn : n ∈ Ico (20 * t ^ 144) (20 * t ^ 144 + 260 * t ^ 144)) :
    4 * Q (AA t) + RR t ≤ (n : ℤ) ∧ (n : ℤ) + RR t ≤ Q (XX t) ∧ n < NN t := by
  rw [mem_Ico] at hn
  have h8 : (10 : ℤ) ^ 8 ≤ (t : ℤ) ^ 8 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht) 8
  have hp136 : (0 : ℤ) ≤ (t : ℤ) ^ 136 := by positivity
  have hp48 : (0 : ℤ) ≤ (t : ℤ) ^ 48 := by positivity
  have e144 : (t : ℤ) ^ 144 = (t : ℤ) ^ 136 * (t : ℤ) ^ 8 := by ring
  have hR : (576 : ℤ) * (t : ℤ) ^ 136 ≤ 2 * (t : ℤ) ^ 144 := by rw [e144]; nlinarith
  have h48 : 12 * (t : ℤ) ^ 48 ≤ (t : ℤ) ^ 144 := by
    have : (t : ℤ) ^ 48 ≤ (t : ℤ) ^ 136 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [e144]; nlinarith
  have hnlo : 20 * (t : ℤ) ^ 144 ≤ n := by exact_mod_cast hn.1
  have hnhi : (n : ℤ) + 1 ≤ 280 * (t : ℤ) ^ 144 := by
    have : n + 1 ≤ 280 * t ^ 144 := by omega
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · have h6 := six_Q (AA t : ℤ)
    have hA : ((AA t : ℕ) : ℤ) = 3 * (t : ℤ) ^ 48 := by unfold AA; push_cast; ring
    have hA3 : ((AA t : ℕ) : ℤ) ^ 3 = 27 * (t : ℤ) ^ 144 := by rw [hA]; ring
    have hA0 : (0 : ℤ) ≤ (AA t : ℕ) := by positivity
    have hRc : ((RR t : ℕ) : ℤ) = 576 * (t : ℤ) ^ 136 := by unfold RR; push_cast; ring
    rw [hRc]; linarith
  · have h6 := six_Q (XX t : ℤ)
    have hX : ((XX t : ℕ) : ℤ) = 12 * (t : ℤ) ^ 48 := by unfold XX; push_cast; ring
    have hX3 : ((XX t : ℕ) : ℤ) ^ 3 = 1728 * (t : ℤ) ^ 144 := by rw [hX]; ring
    have hRc : ((RR t : ℕ) : ℤ) = 576 * (t : ℤ) ^ 136 := by unfold RR; push_cast; ring
    rw [hRc]
    have : 6 * ((n : ℤ) + 576 * (t : ℤ) ^ 136) ≤ 6 * Q (XX t) := by rw [h6, hX3, hX]; linarith
    linarith
  · have h1 := fac_ge t ht
    have : n < 280 * t ^ 144 := by omega
    unfold NN XX
    have : 280 * t ^ 144 ≤ 2 * (12 * t ^ 48) ^ 3 * (PP t).factorial := by
      have e : 2 * (12 * t ^ 48) ^ 3 * (PP t).factorial = 3456 * t ^ 144 * (PP t).factorial := by
        ring
      rw [e]
      have : 0 < t ^ 144 := by positivity
      nlinarith
    omega

lemma hR_ok (t : ℕ) : 6 * LL t * RR t ≤ NN t := by
  unfold LL RR NN XX PP
  apply le_of_eq
  generalize (t ^ 8).factorial = f
  ring

/-- Final real inequality, with all powers abstracted. -/
lemma final_ineq (ε c B M u : ℝ) (hε : 0 < ε) (hc : 0 < c) (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hM1 : 4 * (2 + 8 / c ^ 2) / ε ≤ M) (hM2 : 8 * 2 ^ 58 / (9 * c ^ 2 * ε) ≤ M)
    (hM3 : 8 * (2 ^ 20 * B) / (9 * c ^ 2 * ε) ≤ M) (hu : M ≤ u)
    (S1 S2 E : ℝ) (h1 : S1 ≤ ε / 4 * u ^ 144 + 2 * u ^ 48)
    (h2 : S2 ≤ ε / 4 * u ^ 144 + 8 / c ^ 2 * u ^ 48)
    (h3 : E ≤ (2 ^ 38 * u ^ 335 + B * u ^ 332) / (3 * c * u ^ 96 / 1024) ^ 2) :
    S1 + S2 + E ≤ ε * u ^ 144 := by
  have hu1 : 1 ≤ u := le_trans hM hu
  have hu0 : 0 < u := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  -- small powers
  have p1 : (2 + 8 / c ^ 2) * u ^ 48 ≤ ε / 4 * u ^ 144 := by
    have hu96 : u ≤ u ^ 96 := le_self_pow₀ hu1 (by norm_num)
    have : 4 * (2 + 8 / c ^ 2) / ε ≤ u ^ 96 := by linarith
    rw [div_le_iff₀ hε] at this
    have e : u ^ 144 = u ^ 96 * u ^ 48 := by ring
    rw [e]
    have h48 : 0 < u ^ 48 := by positivity
    nlinarith
  -- the error term
  have e3 : (2 ^ 38 * u ^ 335 + B * u ^ 332) / (3 * c * u ^ 96 / 1024) ^ 2 =
      (2 ^ 58 * u ^ 143 + 2 ^ 20 * B * u ^ 140) / (9 * c ^ 2) := by
    field_simp; ring
  have p2 : 2 ^ 58 * u ^ 143 ≤ (9 * c ^ 2 * ε) / 8 * u ^ 144 := by
    have : 8 * 2 ^ 58 / (9 * c ^ 2 * ε) ≤ u := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    have e : u ^ 144 = u * u ^ 143 := by ring
    rw [e]
    have : 0 < u ^ 143 := by positivity
    nlinarith
  have p3 : 2 ^ 20 * B * u ^ 140 ≤ (9 * c ^ 2 * ε) / 8 * u ^ 144 := by
    have hu4 : u ≤ u ^ 4 := le_self_pow₀ hu1 (by norm_num)
    have : 8 * (2 ^ 20 * B) / (9 * c ^ 2 * ε) ≤ u ^ 4 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    have e : u ^ 144 = u ^ 4 * u ^ 140 := by ring
    rw [e]
    have : 0 < u ^ 140 := by positivity
    nlinarith
  have h3' : E ≤ ε / 4 * u ^ 144 := by
    rw [e3] at h3
    refine le_trans h3 ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Few zeros of `r₅` in a window.** -/
theorem window_five (ε : ℝ) (hε : 0 < ε) : ∃ t0 : ℕ, ∀ t ≥ t0,
    (#{n ∈ Ico (20 * t ^ 144) (20 * t ^ 144 + 260 * t ^ 144) | rs 5 (XX t) (n : ℕ) = 0} : ℝ) ≤
      ε * (t : ℝ) ^ 144 := by
  obtain ⟨Q₁, hQ₁⟩ := tail_small (ε / 4160) (by positivity)
  set Q₂ := max Q₁ 3 with hQ₂
  have hT1 : ∀ P, Tl Q₂ P ≤ ε / 4160 := fun P => le_trans (Tl_mono Q₁ Q₂ P (le_max_left _ _)) (hQ₁ P)
  set c : ℝ := 1 / (6 * (m0 Q₂ : ℝ) ^ 4) with hc
  have hc0 : 0 < c := by have := m0_pos Q₂; positivity
  obtain ⟨k₁, hk₁⟩ := tail_small (ε * c ^ 2 / 16640) (by positivity)
  set k := max k₁ 1 with hk
  have hT2 : ∀ P, Tl k P ≤ ε * c ^ 2 / 16640 :=
    fun P => le_trans (Tl_mono k₁ k P (le_max_left _ _)) (hk₁ P)
  obtain ⟨Qτ, hτ⟩ := tau_small
  set B : ℝ := 2 ^ 57 * ∑' q, gq q + 2 ^ 80 with hB
  have hG : 0 ≤ ∑' q, gq q := tsum_nonneg gq_nonneg
  have hB0 : 0 ≤ B := by positivity
  set M : ℝ := max (max (max 10 (2048000 / c)) (4 * (2 + 8 / c ^ 2) / ε))
    (max (8 * 2 ^ 58 / (9 * c ^ 2 * ε)) (8 * (2 ^ 20 * B) / (9 * c ^ 2 * ε))) with hM
  obtain ⟨t1, ht1⟩ := exists_nat_gt M
  refine ⟨max (max t1 Qτ) (max 10 (k * Q₂.factorial ^ k)), fun t ht => ?_⟩
  have ht10 : 10 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htτ : Qτ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htk : k * Q₂.factorial ^ k ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have htM : M ≤ (t : ℝ) := by
    have : t1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have : (t1 : ℝ) ≤ t := by exact_mod_cast this
    linarith
  have hM10 : 10 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMc : 2048000 / c ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM1 : 4 * (2 + 8 / c ^ 2) / ε ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM2 : 8 * 2 ^ 58 / (9 * c ^ 2 * ε) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : 8 * (2 ^ 20 * B) / (9 * c ^ 2 * ε) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  set u : ℝ := (t : ℝ) with hu
  have hu1 : 1 ≤ u := by linarith
  have hτt := hτ t htτ
  -- parameters
  have hXpos : 1 ≤ XX t := by unfold XX; have := Nat.one_le_pow 48 t (by omega); omega
  have hLpos : 0 < LL t := by unfold LL; have := Nat.factorial_pos (PP t); unfold PP at *; positivity
  have hA : AA t ≤ XX t := by unfold AA XX; omega
  have hk0 : 0 < k := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hH : 1 ≤ 260 * t ^ 144 := by have := Nat.one_le_pow 144 t (by omega); omega
  have hkP : k ≤ PP t / Q₂.factorial ^ k := by
    rw [Nat.le_div_iff_mul_le (pow_pos (Nat.factorial_pos _) k)]
    unfold PP
    exact le_trans htk (Nat.le_self_pow (by norm_num) t)
  have hQ3 : 3 ≤ Q₂ := le_max_right _ _
  set T : ℝ := 3 * c * u ^ 96 / 1024 with hT
  have hT0 : 0 < T := by positivity
  have hTle : T ≤ 1 / (6 * (m0 Q₂ : ℝ) ^ 4) / 4 *
      (((LL t : ℕ) : ℝ) / (4 * (NN t : ℕ)) * ((AA t ^ 4 * (RR t / XX t ^ 2) : ℕ) : ℝ)) -
      (Fr (PP t)).card * (2 * ((LL t : ℕ) : ℝ) / (NN t : ℕ)) *
        (5 * ((XX t : ℕ) : ℝ) ^ 4 * errB (XX t) (NN t) (PP t) (LL t)) := by
    rw [Jl_eq t ht10, ← hc]
    have hER := ER_le t ht10
    have hct : 2048000 ≤ c * u ^ 8 := by
      have h8 : u ≤ u ^ 8 := le_self_pow₀ hu1 (by norm_num)
      have : 2048000 / c ≤ u ^ 8 := by linarith
      rw [div_le_iff₀ hc0] at this; linarith
    have e : u ^ 96 = u ^ 8 * u ^ 88 := by ring
    have h88 : 0 ≤ u ^ 88 := by positivity
    rw [hT, e]
    rw [← hu] at hER
    nlinarith
  have hcw := count_window (XX t) (NN t) (PP t) (LL t) (RR t) (AA t) (20 * t ^ 144) (260 * t ^ 144)
    Q₂ k hXpos (hN5' t ht10) hLpos (hdiv' t ht10) hA (hR_ok t) (window_ok t ht10) hQ3 hk0 hH hkP
    T hT0 hTle
  rw [← hc] at hcw
  have hEw := Ew_total t ht10 hτt
  rw [← hu, ← hB] at hEw
  have hP6 : ((PP t : ℕ) : ℝ) ^ 6 = u ^ 48 := by unfold PP; push_cast; ring
  have hHc : ((260 * t ^ 144 : ℕ) : ℝ) = 260 * u ^ 144 := by push_cast; ring
  rw [hP6, hHc] at hcw
  have h1 : 4 * (260 * u ^ 144 * Tl Q₂ (PP t) + u ^ 48 / 2) ≤ ε / 4 * u ^ 144 + 2 * u ^ 48 := by
    have := hT1 (PP t)
    have hu144 : 0 ≤ u ^ 144 := by positivity
    nlinarith
  have h2 : 16 / c ^ 2 * (260 * u ^ 144 * Tl k (PP t) + u ^ 48 / 2) ≤
      ε / 4 * u ^ 144 + 8 / c ^ 2 * u ^ 48 := by
    have := hT2 (PP t)
    have hu144 : 0 ≤ u ^ 144 := by positivity
    have e : 16 / c ^ 2 * (260 * u ^ 144 * Tl k (PP t) + u ^ 48 / 2) =
        4160 / c ^ 2 * u ^ 144 * Tl k (PP t) + 8 / c ^ 2 * u ^ 48 := by ring
    rw [e]
    have : 4160 / c ^ 2 * u ^ 144 * Tl k (PP t) ≤ 4160 / c ^ 2 * u ^ 144 * (ε * c ^ 2 / 16640) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have e2 : 4160 / c ^ 2 * u ^ 144 * (ε * c ^ 2 / 16640) = ε / 4 * u ^ 144 := by
      field_simp; ring
    linarith
  have h3 : (∑ n ∈ range (NN t), ‖Ew (XX t) (NN t) (PP t) (LL t) n‖ ^ 2) / T ^ 2 ≤
      (2 ^ 38 * u ^ 335 + B * u ^ 332) / (3 * c * u ^ 96 / 1024) ^ 2 :=
    div_le_div_of_nonneg_right hEw (by positivity)
  have := final_ineq ε c B M u hε hc0 hB0 (by linarith) hM1 hM2 hM3 htM _ _ _ h1 h2 h3
  linarith

end Weyl

#print axioms Weyl.window_five
#print axioms Weyl.window_ok
#print axioms Weyl.hR_ok
