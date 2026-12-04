import Proofs.FourAsymp

/-!
# Almost-all-4: the mean square of the error at the chosen parameters

`a₁ = t¹⁰+1`, `a₂ = 2t¹⁰`, `R = t⁸`, `Λ = t⁹`, `Λ₀ = t`, `H = 6t⁴`, `F = (12t¹⁴)!`,
`L = t³F`, `N = 32t³⁰F`; with `w = t^{1/600}`:
`∑_{n<N} |E(n)|² ≤ M·w^{25104}` (note `t⁴² = w^{25200}`).
-/

set_option linter.mathlibStandardSet false

namespace Weyl

open Finset

set_option maxRecDepth 100000

/-- The factorial making all small moduli divide `N`. -/
def Fq4 (t : ℕ) : ℕ := (12 * t ^ 14).factorial

def N4 (t : ℕ) : ℕ := 32 * t ^ 30 * Fq4 t

def L4 (t : ℕ) : ℕ := t ^ 3 * Fq4 t

/-- `w = t^{1/600}`. -/
noncomputable def ww (t : ℕ) : ℝ := (t : ℝ) ^ (((600 : ℕ) : ℝ)⁻¹)

lemma ww_pow (t : ℕ) : ww t ^ 600 = t :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg t) (by norm_num)

lemma ww_one (t : ℕ) (ht : 1 ≤ t) : 1 ≤ ww t :=
  Real.one_le_rpow (by exact_mod_cast ht) (by positivity)

lemma Fq4_pos (t : ℕ) : 1 ≤ Fq4 t := Nat.factorial_pos _

lemma Fq4_dvd (t q : ℕ) (h1 : 1 ≤ q) (h : q ≤ 12 * t ^ 14) : q ∣ Fq4 t := Nat.dvd_factorial h1 h

lemma Eapp_bd : ∃ cE : ℝ, ∀ t : ℕ, 1 ≤ t → Bd (ww t) cE 4186 (Eapp (t ^ 9)) := by
  refine ⟨144 * Cs ^ ((1 : ℝ) / 4) * (1 + ((5400 : ℕ) : ℝ) + 1), fun t ht => ?_⟩
  have hw := ww_one t ht
  have hu : (t : ℝ) = ww t ^ 600 := (ww_pow t).symm
  generalize ww t = w at hw hu ⊢
  have hw0 : 0 ≤ w := by linarith
  unfold Eapp
  have e1 : ((t ^ 9 : ℕ) : ℝ) = w ^ 5400 := by push_cast; rw [hu]; ring
  rw [e1, rpow_w w hw0 5400 4185 (by norm_num)]
  have hc : 0 ≤ 144 * Cs ^ ((1 : ℝ) / 4) := by have := Cs_pos; positivity
  have h3 := Bd.mul hw (Bd.cw hw0 _ hc 4185)
    (Bd_log (w ^ 5400) 1 w 5400 (one_le_pow₀ hw) (by rw [one_mul]) le_rfl hw)
  exact h3

lemma Eapx_bd : ∃ cX : ℝ, ∀ t : ℕ, 1 ≤ t → Bd (ww t) cX 466 (Eapx t) := by
  refine ⟨144 * Cs ^ ((1 : ℝ) / 4) * (1 + ((600 : ℕ) : ℝ) + 1), fun t ht => ?_⟩
  have hw := ww_one t ht
  have hu : (t : ℝ) = ww t ^ 600 := (ww_pow t).symm
  generalize ww t = w at hw hu ⊢
  have hw0 : 0 ≤ w := by linarith
  unfold Eapx
  rw [hu, rpow_w w hw0 600 465 (by norm_num)]
  have hc : 0 ≤ 144 * Cs ^ ((1 : ℝ) / 4) := by have := Cs_pos; positivity
  have h3 := Bd.mul hw (Bd.cw hw0 _ hc 465)
    (Bd_log (w ^ 600) 1 w 600 (one_le_pow₀ hw) (by rw [one_mul]) le_rfl hw)
  exact h3

set_option maxHeartbeats 4000000 in
/-- **The mean square of the error term**, `≤ M·w^{25104}`. -/
theorem err_final : ∃ M : ℝ, ∀ t : ℕ, 200 ≤ t →
    ∑ n ∈ range (N4 t),
      ‖Ew4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) (N4 t) t (L4 t) n‖ ^ 2 ≤
      M * ww t ^ 25104 := by
  obtain ⟨K, hK1, hK⟩ := tauK
  obtain ⟨cE, hcE⟩ := Eapp_bd
  obtain ⟨MB, hMB⟩ := B_bd K
  obtain ⟨M1, hM1⟩ := T1_bd K (7 * K) MB
  obtain ⟨M2, hM2⟩ := T2_bd K (7 * K) cE
  refine ⟨M1 + M2, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hw := ww_one t ht1
  have hu : (t : ℝ) = ww t ^ 600 := (ww_pow t).symm
  have hEb := hcE t ht1
  have hF1 := Fq4_pos t
  have hFd := Fq4_dvd t
  unfold N4 L4
  generalize Fq4 t = F at hF1 hFd ⊢
  generalize ww t = w at hw hu hEb ⊢
  have hw0 : 0 ≤ w := by linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hwK : 1 ≤ K * w ^ 24 := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hw)
  -- divisor bounds
  set D : ℝ := 10 * K * w ^ 20 with hDdef
  set D' : ℕ := ⌈2 * K * w ^ 24⌉₊ with hD'def
  have htau24 : ∀ n : ℕ, n ≠ 0 → n ≤ 2 * t ^ 24 → n.divisors.card ≤ D' := by
    intro n hn hle
    have h1 : (n : ℝ) ≤ (2 * w ^ 24) ^ 600 := by
      have : (n : ℝ) ≤ 2 * (t : ℝ) ^ 24 := by exact_mod_cast hle
      rw [hu] at this
      have h2 : (2 : ℝ) ≤ 2 ^ 600 := le_self_pow₀ (by norm_num) (by norm_num)
      have h3 : (0 : ℝ) ≤ (w ^ 600) ^ 24 := by positivity
      calc (n : ℝ) ≤ 2 * (w ^ 600) ^ 24 := this
        _ ≤ 2 ^ 600 * (w ^ 600) ^ 24 := mul_le_mul_of_nonneg_right h2 h3
        _ = (2 * w ^ 24) ^ 600 := by ring
    have h3 := hK n hn (2 * w ^ 24) (by positivity) h1
    have h4 : (n.divisors.card : ℝ) ≤ (D' : ℝ) :=
      le_trans h3 (le_trans (le_of_eq (by ring)) (Nat.le_ceil _))
    exact_mod_cast h4
  have hD'r : (D' : ℝ) ≤ 3 * K * w ^ 24 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * K * w ^ 24 by positivity)
    rw [hD'def]; linarith
  have bD' : Bd w (3 * K) 24 (D' : ℝ) := ⟨Nat.cast_nonneg _, hD'r⟩
  have bD : Bd w (10 * K) 20 D := ⟨by positivity, le_rfl⟩
  have hDfact : ∀ n < max ((2 * t ^ 10) ^ 2) (6 * t ^ 4 * t ^ 10),
      ((n + 1).divisors.card : ℝ) ≤ D := by
    intro n hn
    have e1 : (2 * t ^ 10) ^ 2 = 4 * t ^ 20 := by ring
    have e2 : 6 * t ^ 4 * t ^ 10 = 6 * t ^ 14 := by ring
    have e3 : t ^ 14 ≤ t ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [e1, e2, lt_max_iff] at hn
    have hn' : n + 1 ≤ 10 * t ^ 20 := by omega
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ (10 * w ^ 20) ^ 600 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 10 * (t : ℝ) ^ 20 := by exact_mod_cast hn'
      rw [hu] at this
      have h2 : (10 : ℝ) ≤ 10 ^ 600 := le_self_pow₀ (by norm_num) (by norm_num)
      have h3 : (0 : ℝ) ≤ (w ^ 600) ^ 20 := by positivity
      calc ((n + 1 : ℕ) : ℝ) ≤ 10 * (w ^ 600) ^ 20 := this
        _ ≤ 10 ^ 600 * (w ^ 600) ^ 20 := mul_le_mul_of_nonneg_right h2 h3
        _ = (10 * w ^ 20) ^ 600 := by ring
    have := hK (n + 1) (by omega) (10 * w ^ 20) (by positivity) h1
    rw [hDdef]; linarith
  have hD'W : ∀ z ∈ V (t ^ 8), W z ≠ 0 → (W z).natAbs.divisors.card ≤ D' := by
    intro z hz hW
    have hb := W_bound (t ^ 8) z hz
    have h1 : ((W z).natAbs : ℤ) ≤ 2 * (t : ℤ) ^ 24 := by
      rw [Int.natCast_natAbs]; push_cast at hb
      have : ((t : ℤ) ^ 8) ^ 3 = (t : ℤ) ^ 24 := by ring
      linarith
    have h2 : (W z).natAbs ≤ 2 * t ^ 24 := by exact_mod_cast h1
    exact htau24 _ (Int.natAbs_ne_zero.mpr hW) h2
  -- J₂
  have hJ2 := J2_le (t ^ 8) D' (fun n hn1 hn2 => htau24 n (by omega) (by
      have : (t ^ 8) ^ 3 = t ^ 24 := by ring
      omega))
  have bJ : Bd w (7 * K) 9624 ((J2 (t ^ 8) : ℕ) : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have h1 : ((J2 (t ^ 8) : ℕ) : ℝ) ≤ (t : ℝ) ^ 16 * (1 + 2 * D') := by
      have : ((J2 (t ^ 8) : ℕ) : ℝ) ≤ ((t ^ 8 * t ^ 8 + t ^ 8 * t ^ 8 * (2 * D') : ℕ) : ℝ) := by
        exact_mod_cast hJ2
      refine le_trans this (le_of_eq ?_)
      push_cast; ring
    rw [hu] at h1
    have h0 : (0 : ℝ) ≤ (w ^ 600) ^ 16 := by positivity
    calc _ ≤ (w ^ 600) ^ 16 * (1 + 2 * (D' : ℝ)) := h1
      _ ≤ (w ^ 600) ^ 16 * (7 * K * w ^ 24) := by
          apply mul_le_mul_of_nonneg_left _ h0; nlinarith
      _ = 7 * K * w ^ 9624 := by ring
  -- the parameter conditions
  have hY : 2 * t ^ 10 - (t ^ 10 + 1) + 1 = t ^ 10 := by
    have := Nat.one_le_pow 10 t (by omega); omega
  have p10 := Nat.one_le_pow 10 t (by omega)
  have p9 := Nat.one_le_pow 9 t (by omega)
  have h2 : 2 ≤ t ^ 10 + 1 := by omega
  have h12 : t ^ 10 + 1 ≤ 2 * t ^ 10 := by omega
  have hΛ₀Λ : t ≤ t ^ 9 := Nat.le_self_pow (by norm_num) t
  have hΛa : 6 * t ^ 9 ≤ 2 * t ^ 10 := by
    have : t ^ 10 = t ^ 9 * t := by ring
    rw [this]; nlinarith
  have hL : 1 ≤ t ^ 3 * F := by
    have : 0 < t ^ 3 * F := by positivity
    omega
  have hdiv : ∀ q, 1 ≤ q → q ≤ max (t ^ 9) (2 * (6 * t ^ 4 * (2 * t ^ 10 - (t ^ 10 + 1) + 1))) →
      q ∣ 32 * t ^ 30 * F := by
    intro q h1 hq
    rw [hY] at hq
    have e1 : 2 * (6 * t ^ 4 * t ^ 10) = 12 * t ^ 14 := by ring
    have e2 : t ^ 9 ≤ t ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [e1] at hq
    have : q ≤ 12 * t ^ 14 := le_trans hq (max_le (by omega) le_rfl)
    exact Dvd.dvd.mul_left (hFd q h1 this) _
  have hsep : 2 * (t ^ 3 * F) * t ^ 2 < 32 * t ^ 30 * F := by
    have e : 2 * (t ^ 3 * F) * t ^ 2 = 2 * t ^ 5 * F := by ring
    rw [e]
    have : t ^ 5 ≤ t ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : 0 < t ^ 5 * F := by positivity
    nlinarith
  have hfar : 6 * ((t ^ 8 : ℕ) : ℤ) ^ 3 < (((6 * t ^ 4 : ℕ) : ℤ) + 1) * ((t ^ 10 + 1 : ℕ) : ℤ) ^ 2 := by
    push_cast
    have e : ((t : ℤ) ^ 8) ^ 3 = (t : ℤ) ^ 4 * ((t : ℤ) ^ 10) ^ 2 := by ring
    rw [e]
    have ha : 0 < (t : ℤ) ^ 4 := by positivity
    have hb : 0 < (t : ℤ) ^ 10 := by positivity
    nlinarith
  have hH : 1 ≤ 6 * t ^ 4 := by have := Nat.one_le_pow 4 t (by omega); omega
  have hN : ((2 * t ^ 10 : ℕ) : ℤ) ^ 3 + 2 * ((t ^ 8 : ℕ) : ℤ) ^ 3 < ((32 * t ^ 30 * F : ℕ) : ℤ) := by
    have h24 : t ^ 24 ≤ t ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : (2 * t ^ 10) ^ 3 + 2 * (t ^ 8) ^ 3 < 32 * t ^ 30 * F := by
      have e : (2 * t ^ 10) ^ 3 + 2 * (t ^ 8) ^ 3 = 8 * t ^ 30 + 2 * t ^ 24 := by ring
      rw [e]
      have : 1 ≤ t ^ 30 := Nat.one_le_pow 30 t (by omega)
      nlinarith
    exact_mod_cast this
  have hKN : 2 * ((2 * t ^ 10 - (t ^ 10 + 1) + 1 : ℕ) : ℝ) *
      ((6 * t ^ 4 * (2 * t ^ 10 - (t ^ 10 + 1) + 1) : ℕ) : ℝ) ≤ ((32 * t ^ 30 * F : ℕ) : ℝ) := by
    rw [hY]
    have : 2 * t ^ 10 * (6 * t ^ 4 * t ^ 10) ≤ 32 * t ^ 30 * F := by
      have e : 2 * t ^ 10 * (6 * t ^ 4 * t ^ 10) = 12 * t ^ 24 := by ring
      rw [e]
      have h24 : t ^ 24 ≤ t ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 32 * t ^ 30 * 1 ≤ 32 * t ^ 30 * F := Nat.mul_le_mul_left _ hF1
      omega
    exact_mod_cast this
  have hE := err_explicit (t ^ 10 + 1) (2 * t ^ 10) (t ^ 8) (32 * t ^ 30 * F) (t ^ 9) t (t ^ 3 * F)
    (6 * t ^ 4) h2 h12 p9 ht1 hΛ₀Λ hΛa hL hdiv hsep hfar hH hN hKN D (by positivity)
    (by rw [hY]; exact hDfact) D' hD'W
  simp only [hY] at hE
  refine le_trans hE ?_
  have bB := hMB w ((2 * t ^ 10 : ℕ) : ℝ) ((t ^ 9 : ℕ) : ℝ) D hw hK1
    (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) bD
  have b1 := hM1 w ((t ^ 10 : ℕ) : ℝ) ((6 * t ^ 4 : ℕ) : ℝ) ((6 * t ^ 4 * t ^ 10 : ℕ) : ℝ)
    ((t ^ 8 : ℕ) : ℝ) ((J2 (t ^ 8) : ℕ) : ℝ) D (D' : ℝ) (BminA (2 * t ^ 10) (t ^ 9) D) hw hK1
    (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring)
    (by push_cast; rw [hu]; ring) bJ bD bD' bB
  have b2 := hM2 w (F : ℝ) (Eapp (t ^ 9)) ((32 * t ^ 30 * F : ℕ) : ℝ) ((t ^ 9 : ℕ) : ℝ)
    ((2 * t ^ 10 : ℕ) : ℝ) ((t ^ 10 : ℕ) : ℝ) ((t ^ 10 + 1 : ℕ) : ℝ) ((t ^ 3 * F : ℕ) : ℝ) (t : ℝ)
    ((J2 (t ^ 8) : ℕ) : ℝ) D (D' : ℝ) ((t ^ 8 : ℕ) : ℝ) hw hK1 (by exact_mod_cast hF1) hEb
    (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring)
    (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring)
    hu (by push_cast; rw [hu]; ring) bJ bD bD'
  exact (Bd.mono hw (show max 24946 25104 ≤ 25104 by norm_num) (Bd.add hw b1 b2)).2

end Weyl

#print axioms Weyl.err_final
