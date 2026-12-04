import Proofs.FourMinor
import Proofs.PointwiseS

/-!
# Almost-all-4: an explicit bound for the mean square of the error

All hypotheses of `err_total` are discharged:
- the major-arc approximation (`major_approx_pow`);
- the pointwise complete-sum bound (`Scomp_pointwise`);
- the first-derivative majorant (`hg_gA4`);
- the minor arcs (`fA_minor`).

Theorem A then bounds `∑|f_A|²|f_B|⁴`.
-/

namespace Weyl

open Finset

/-- `s(q) = 8τ(q)⁴q^{-1/3}/q ≥ ‖S(q,a)‖⁴`. -/
noncomputable def sq4 (q : ℕ) : ℝ :=
  if q = 0 then 0 else 8 * (q.divisors.card : ℝ) ^ 4 * (q : ℝ) ^ (-(1 : ℝ) / 3) / q

lemma sq4_nonneg (q : ℕ) : 0 ≤ sq4 q := by unfold sq4; split_ifs <;> positivity

lemma hs_sq4 (q : ℕ) (a : ℤ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ)) : ‖Scomp q a‖ ^ 4 ≤ sq4 q := by
  unfold sq4; rw [if_neg hq.ne']
  have h := Scomp_pointwise q hq a hcop
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqr]; linarith

/-- The major-arc approximation error, uniform over `q ≤ Λ`. -/
noncomputable def Eapp (Λ : ℕ) : ℝ :=
  144 * Cs ^ ((1 : ℝ) / 4) * (Λ : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log Λ)

set_option maxHeartbeats 2000000 in
/-- **Explicit mean square of the error term.** -/
theorem err_explicit (a₁ a₂ R N Λ Λ₀ L H : ℕ) (h2 : 2 ≤ a₁) (h12 : a₁ ≤ a₂)
    (hΛ1 : 1 ≤ Λ) (hΛ₀1 : 1 ≤ Λ₀) (hΛ₀Λ : Λ₀ ≤ Λ) (hΛa : 6 * Λ ≤ a₂) (hL : 1 ≤ L)
    (hdiv : ∀ q, 1 ≤ q → q ≤ max Λ (2 * (H * (a₂ - a₁ + 1))) → q ∣ N)
    (hsep : 2 * L * Λ₀ ^ 2 < N)
    (hfar : 6 * (R : ℤ) ^ 3 < ((H : ℤ) + 1) * (a₁ : ℤ) ^ 2) (hH : 1 ≤ H)
    (hN : (a₂ : ℤ) ^ 3 + 2 * R ^ 3 < N)
    (hKN : 2 * ((a₂ - a₁ + 1 : ℕ) : ℝ) * (H * (a₂ - a₁ + 1) : ℕ) ≤ N)
    (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n, n < max (a₂ ^ 2) (H * (a₂ - a₁ + 1)) → ((n + 1).divisors.card : ℝ) ≤ D)
    (D' : ℕ) (hD' : ∀ z ∈ V R, W z ≠ 0 → (W z).natAbs.divisors.card ≤ D') :
    ∑ n ∈ range N, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2 ≤
      4 * Real.sqrt (BminA a₂ Λ D) *
        (((a₂ - a₁ + 1 : ℕ) : ℝ) * J2 R + Real.sqrt ((J2 R : ℝ) *
          (2 * H * (2 * H * ((a₂ - a₁ + 1 : ℕ) : ℝ) + 4 * D * (6 * (H * (a₂ - a₁ + 1) : ℕ) *
            (1 + Real.log (2 * (H * (a₂ - a₁ + 1) : ℕ))))) * J2 R +
          8 * H * D * (1 + Real.log (H * (a₂ - a₁ + 1) : ℕ)) *
            (1 + 2 * Real.log (1 + ((a₂ - a₁ + 1 : ℕ) : ℝ))) *
            (2 * (H * (a₂ - a₁ + 1) : ℕ) * J2 R + D' * (R : ℝ) ^ 4)))) +
      (8 * Eapp Λ ^ 4 * (N * Λ / (a₂ : ℝ) ^ 3 + Λ) + 64 * D ^ 4 *
        (2 * ((a₂ - a₁ + 1 : ℕ) : ℝ) ^ 4 *
          (3 * (4 * N / (((a₂ - a₁ + 1 : ℕ) : ℝ) * (a₁ : ℝ) ^ 2)) ^ 3 + 2) / (L : ℝ) ^ 2 +
         (Λ₀ : ℝ) ^ (-(1 : ℝ) / 3) * (((a₂ - a₁ + 1 : ℕ) : ℝ) ^ 4 *
          (6 * (4 * N / (((a₂ - a₁ + 1 : ℕ) : ℝ) * (a₁ : ℝ) ^ 2)) + 5)))) *
        ((Λ : ℝ) * J2 R + D' * (R : ℝ) ^ 4) / N := by
  have hN0 : 0 < N := by
    have : (0 : ℤ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set Y : ℕ := a₂ - a₁ + 1 with hYdef
  have hYeq : ((((a₂ : ℤ) - (a₁ : ℤ) + 1 : ℤ)) : ℝ) = (Y : ℝ) := by
    simp only [Y]; push_cast [Nat.cast_sub h12]; ring
  have hY1 : (1 : ℝ) ≤ Y := by simp only [Y]; exact_mod_cast (show 1 ≤ a₂ - a₁ + 1 by omega)
  have ha2r : (1 : ℝ) ≤ a₂ := by exact_mod_cast (show 1 ≤ a₂ by omega)
  have ha1r : (2 : ℝ) ≤ a₁ := by exact_mod_cast h2
  have hΛr : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ1
  have hΛar : 6 * (Λ : ℝ) ≤ a₂ := by exact_mod_cast hΛa
  set δ : ℕ → ℝ := fun q => (Λ : ℝ) / (2 * q * (a₂ : ℝ) ^ 3)
  set E := Eapp Λ
  have hE : 0 ≤ E := by
    simp only [E, Eapp]
    have := Real.log_nonneg hΛr
    have : 0 ≤ Cs := Cs_pos.le
    positivity
  -- approximation
  have happrox : ∀ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q → q ≤ Λ → IsCoprime a (q : ℤ) → |β| ≤ δ q →
      ‖fA (a₁ : ℤ) (a₂ : ℤ) ((a : ℝ) / q + β) - Scomp q a * fA (a₁ : ℤ) (a₂ : ℤ) β‖ ≤ E := by
    intro q a β hq1 hqΛ hcop hβ
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqΛr : (q : ℝ) ≤ Λ := by exact_mod_cast hqΛ
    have hβ' : |β| * ((a₂ : ℤ) : ℝ) ^ 2 ≤ 1 / (12 * q) := by
      push_cast
      have h1 : |β| * (a₂ : ℝ) ^ 2 ≤ Λ / (2 * q * (a₂ : ℝ)) := by
        calc |β| * (a₂ : ℝ) ^ 2 ≤ δ q * (a₂ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hβ (by positivity)
          _ = Λ / (2 * q * (a₂ : ℝ)) := by simp only [δ]; field_simp
      refine le_trans h1 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h := major_approx_pow q (by omega) a hcop (a₁ : ℤ) (a₂ : ℤ) (by positivity) β hβ'
    rw [← fA_eq_GQ, ← fA_eq_GQ] at h
    refine le_trans h ?_
    simp only [E, Eapp]
    have hlog : Real.log q ≤ Real.log Λ := Real.log_le_log (by linarith) hqΛr
    have hpow : (q : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) ≤ (Λ : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) :=
      Real.rpow_le_rpow (by linarith) hqΛr (by norm_num)
    have hC : 0 ≤ 144 * Cs ^ ((1 : ℝ) / 4) := by have := Cs_pos.le; positivity
    have hl0 : 0 ≤ 1 + Real.log q := by have := Real.log_nonneg hqr; linarith
    calc 144 * Cs ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log q)
        ≤ 144 * Cs ^ ((1 : ℝ) / 4) * (Λ : ℝ) ^ ((3 : ℝ) / 4 + 1 / 40) * (1 + Real.log q) := by gcongr
      _ ≤ _ := by gcongr
  -- minor arcs
  have hDa : ∀ n ∈ range (a₂ ^ 2), ((n + 1).divisors.card : ℝ) ≤ D :=
    fun n hn => hD n (lt_of_lt_of_le (mem_range.mp hn) (le_max_left _ _))
  have hminor : ∀ (α : ℝ) (q : ℕ) (a : ℤ), 0 < q → q ≤ 2 * a₂ ^ 2 → IsCoprime a (q : ℤ) →
      |α - a / q| ≤ 1 / (q * (((2 * a₂ ^ 2 : ℕ) : ℝ) + 1)) → ¬ (q ≤ Λ ∧ |α - a / q| ≤ δ q) →
      ‖fA (a₁ : ℤ) (a₂ : ℤ) α‖ ^ 2 ≤ 4 * Real.sqrt (BminA a₂ Λ D) :=
    fun α q a hq hqK hcop hβK hmin => fA_minor a₁ a₂ Λ h2 h12 hΛ1 D hD0 hDa α q a hq hqK hcop hβK hmin
  have hET := err_total (a₁ : ℤ) (a₂ : ℤ) R N Λ Λ₀ L (2 * a₂ ^ 2) hN0
    (fun q h1 h2 => hdiv q h1 (le_trans h2 (le_max_left _ _))) hΛ₀Λ hsep (Nat.mul_pos (by norm_num) (pow_pos (by omega) 2))
    δ E hE happrox sq4 sq4_nonneg hs_sq4 (gA4 (a₁ : ℤ) (a₂ : ℤ) N)
    (fun m => hg_gA4 _ _ N hN0 (by omega) (by exact_mod_cast h12) m)
    (4 * Real.sqrt (BminA a₂ Λ D)) (by positivity) hminor
  refine le_trans hET ?_
  -- Theorem A
  have hTA := theoremA (a₁ : ℤ) (a₂ : ℤ) a₂ H Y R N (Y : ℝ) (by exact_mod_cast (show 1 ≤ a₁ by omega))
    le_rfl (by simp only [Y]; push_cast [Nat.cast_sub h12]; omega) (by rw [← hYeq]; push_cast; exact le_rfl)
    hY1 hfar (by simp only [Y]; nlinarith) D hD0
    (fun n hn => hD n (lt_of_lt_of_le (mem_range.mp hn) (le_max_right _ _))) D' hD'
    (fun q hq => hdiv q (mem_Icc.mp hq).1 (le_trans (mem_Icc.mp hq).2 (le_max_right _ _)))
    hN (by exact_mod_cast hKN)
  have hcard : ((Icc (a₁ : ℤ) (a₂ : ℤ)).card : ℝ) = Y := by
    rw [Int.card_Icc]; simp only [Y]
    have : ((a₂ : ℤ) + 1 - a₁).toNat = a₂ - a₁ + 1 := by omega
    rw [this]
  rw [hcard] at hTA
  set SA := ∑ j ∈ range N, ‖fA (a₁ : ℤ) (a₂ : ℤ) ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4
  set TA := (Y : ℝ) * J2 R + Real.sqrt ((J2 R : ℝ) *
          (2 * H * (2 * H * (Y : ℝ) + 4 * D * (6 * (H * Y : ℕ) *
            (1 + Real.log (2 * (H * Y : ℕ))))) * J2 R +
          8 * H * D * (1 + Real.log (H * Y : ℕ)) * (1 + 2 * Real.log (1 + (Y : ℝ))) *
            (2 * (H * Y : ℕ) * J2 R + D' * (R : ℝ) ^ 4)))
  have hSA : SA ≤ N * TA := hTA
  -- the arcs
  set Gc : ℝ := 2 * (Y : ℝ) ^ 4 * (3 * (4 * N / ((Y : ℝ) * (a₁ : ℝ) ^ 2)) ^ 3 + 2) / (L : ℝ) ^ 2
  set Gf : ℝ := (Y : ℝ) ^ 4 * (6 * (4 * N / ((Y : ℝ) * (a₁ : ℝ) ^ 2)) + 5)
  set G : ℝ := 8 * E ^ 4 * (N * Λ / (a₂ : ℝ) ^ 3 + Λ) + 64 * D ^ 4 * (Gc + (Λ₀ : ℝ) ^ (-(1 : ℝ) / 3) * Gf)
  have hGc : 0 ≤ Gc := by positivity
  have hGf : 0 ≤ Gf := by positivity
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hperq : ∀ q ∈ Icc 1 Λ, (q : ℝ) * (∑ m ∈ Icc (-((⌊(N : ℝ) * δ q⌋₊ : ℕ) : ℤ)) (⌊(N : ℝ) * δ q⌋₊),
      W4 E sq4 (gA4 (a₁ : ℤ) (a₂ : ℤ) N) Λ₀ L q m) ≤ G := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqΛ : q ≤ Λ := (mem_Icc.mp hq).2
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqr0 : (0 : ℝ) < q := by linarith
    set Lf := ⌊(N : ℝ) * δ q⌋₊
    have hLf : (Lf : ℝ) ≤ N * δ q := Nat.floor_le (by positivity)
    have hLfa : (Lf : ℝ) * ((a₂ : ℤ) : ℝ) ^ 2 ≤ N / 2 := by
      push_cast
      calc (Lf : ℝ) * (a₂ : ℝ) ^ 2 ≤ N * δ q * (a₂ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hLf (by positivity)
        _ = N * (Λ / (2 * q * a₂)) := by simp only [δ]; field_simp
        _ ≤ N / 2 := by
            rw [mul_div_assoc']
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hql : (Λ : ℝ) ≤ q * a₂ := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hql hNr.le]
    have hW := sum_W4_le (a₁ : ℤ) (a₂ : ℤ) N Lf Λ₀ L q (by exact_mod_cast (show 1 ≤ a₁ by omega))
      (by exact_mod_cast h12) hLfa hL E sq4 (sq4_nonneg q)
    rw [hYeq] at hW
    push_cast at hW
    have hτ : ((q.divisors.card : ℕ) : ℝ) ≤ D := by
      have := hD (q - 1) (lt_of_lt_of_le (by
        have : q ≤ a₂ ^ 2 := le_trans hqΛ (by nlinarith); omega) (le_max_left _ _))
      rwa [show q - 1 + 1 = q by omega] at this
    have hsq : (q : ℝ) * sq4 q ≤ 8 * D ^ 4 * (q : ℝ) ^ (-(1 : ℝ) / 3) := by
      unfold sq4; rw [if_neg (by omega)]
      rw [mul_div_cancel₀ _ hqr0.ne']
      have : ((q.divisors.card : ℕ) : ℝ) ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 4
      have h0 : 0 ≤ (q : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
      nlinarith
    have hE1 : (q : ℝ) * (8 * E ^ 4 * (2 * Lf + 1)) ≤ 8 * E ^ 4 * (N * Λ / (a₂ : ℝ) ^ 3 + Λ) := by
      have hqL : (q : ℝ) * (2 * Lf + 1) ≤ N * Λ / (a₂ : ℝ) ^ 3 + Λ := by
        have h1 : (q : ℝ) * (2 * Lf) ≤ N * Λ / (a₂ : ℝ) ^ 3 := by
          calc (q : ℝ) * (2 * Lf) ≤ q * (2 * (N * δ q)) := by gcongr
            _ = N * Λ / (a₂ : ℝ) ^ 3 := by simp only [δ]; field_simp
        have h2 : (q : ℝ) ≤ Λ := by exact_mod_cast hqΛ
        nlinarith
      have : 0 ≤ 8 * E ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hqL this]
    have hite : (q : ℝ) * (8 * sq4 q * (if q ≤ Λ₀ then Gc else Gf)) ≤
        64 * D ^ 4 * (Gc + (Λ₀ : ℝ) ^ (-(1 : ℝ) / 3) * Gf) := by
      have e : (q : ℝ) * (8 * sq4 q * (if q ≤ Λ₀ then Gc else Gf)) =
          8 * ((q : ℝ) * sq4 q) * (if q ≤ Λ₀ then Gc else Gf) := by ring
      rw [e]
      have hD4 : 0 ≤ 8 * D ^ 4 := by positivity
      split_ifs with hc
      · have hp : (q : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hqr (by norm_num)
        have h1 : (q : ℝ) * sq4 q ≤ 8 * D ^ 4 := by nlinarith
        have : 0 ≤ (Λ₀ : ℝ) ^ (-(1 : ℝ) / 3) * Gf := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 hGc]
      · push Not at hc
        have hp : (q : ℝ) ^ (-(1 : ℝ) / 3) ≤ (Λ₀ : ℝ) ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hΛ₀1) (by exact_mod_cast hc.le) (by norm_num)
        have h1 : (q : ℝ) * sq4 q ≤ 8 * D ^ 4 * (Λ₀ : ℝ) ^ (-(1 : ℝ) / 3) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hGf]
    have hWq := mul_le_mul_of_nonneg_left hW hqr0.le
    have : (q : ℝ) * (8 * E ^ 4 * (2 * Lf + 1) + 8 * sq4 q * (if q ≤ Λ₀ then Gc else Gf)) ≤ G := by
      rw [mul_add]; simp only [G]; linarith
    refine le_trans hWq (le_trans (le_of_eq ?_) this)
    simp only [Gc, Gf]
  have hcnt := sum_cntW_le R Λ D' hD'
  have hcntR : (∑ q ∈ Icc 1 Λ, (cntW R q : ℝ)) ≤ Λ * J2 R + D' * (R : ℝ) ^ 4 := by exact_mod_cast hcnt
  have hG0 : 0 ≤ G := by
    have := Real.rpow_nonneg (Nat.cast_nonneg Λ₀ : (0 : ℝ) ≤ Λ₀) (-(1 : ℝ) / 3)
    positivity
  have hsumq : ∑ q ∈ Icc 1 Λ, (q : ℝ) * (∑ m ∈ Icc (-((⌊(N : ℝ) * δ q⌋₊ : ℕ) : ℤ)) (⌊(N : ℝ) * δ q⌋₊),
      W4 E sq4 (gA4 (a₁ : ℤ) (a₂ : ℤ) N) Λ₀ L q m) * cntW R q ≤ G * ((Λ : ℝ) * J2 R + D' * (R : ℝ) ^ 4) := by
    calc _ ≤ ∑ q ∈ Icc 1 Λ, G * (cntW R q : ℝ) :=
          sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hperq q hq) (Nat.cast_nonneg _)
      _ = G * ∑ q ∈ Icc 1 Λ, (cntW R q : ℝ) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcntR hG0
  have hU0 : 0 ≤ 4 * Real.sqrt (BminA a₂ Λ D) := by positivity
  calc 1 / (N : ℝ) * (4 * Real.sqrt (BminA a₂ Λ D) * SA + _)
      ≤ 1 / (N : ℝ) * (4 * Real.sqrt (BminA a₂ Λ D) * (N * TA) +
          G * ((Λ : ℝ) * J2 R + D' * (R : ℝ) ^ 4)) := by
        gcongr
    _ = _ := by simp only [G, Gc, Gf, TA, E]; field_simp

end Weyl
#print axioms Weyl.err_explicit
