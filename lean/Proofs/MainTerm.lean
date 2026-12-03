import Proofs.Decomp

/-!
# Major arcs: the main term `R_w(n) ≈ 𝔖_P(n)·J(n)`

Unfolding the weights, `R_w(n)` is a sum over the arcs `a/q` and offsets `m`; replacing
`f(a/q + m/N)` by `S(q, a)·f(m/N)` (the near-rational approximation) factorises it as the
truncated singular series times the singular integral:

  |R_w(n) − 𝔖_P(n)·J(n)| ≤ #Fr·(2L/N)·5X⁴·err,   𝔖_P(n) = ∑_{a/q, q ≤ P} S(q, a)⁵·e(−an/q).
-/

namespace Weyl

open Complex Finset

/-- The truncated singular series. -/
noncomputable def SS (P n : ℕ) : ℂ :=
  ∑ p ∈ Fr P, Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1 * n))

lemma pow5_sub (u v : ℂ) (M : ℝ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖u ^ 5 - v ^ 5‖ ≤ 5 * M ^ 4 * ‖u - v‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hu
  have e : u ^ 5 - v ^ 5 = (u - v) * (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4) := by ring
  rw [e, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 : ‖u ^ 4‖ ≤ M ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu 4
  have h2 : ‖u ^ 3 * v‖ ≤ M ^ 4 := by
    rw [norm_mul, norm_pow]
    calc ‖u‖ ^ 3 * ‖v‖ ≤ M ^ 3 * M :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 3) hv (norm_nonneg _) (by positivity)
      _ = M ^ 4 := by ring
  have h3 : ‖u ^ 2 * v ^ 2‖ ≤ M ^ 4 := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖u‖ ^ 2 * ‖v‖ ^ 2 ≤ M ^ 2 * M ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
            (by positivity) (by positivity)
      _ = M ^ 4 := by ring
  have h4 : ‖u * v ^ 3‖ ≤ M ^ 4 := by
    rw [norm_mul, norm_pow]
    calc ‖u‖ * ‖v‖ ^ 3 ≤ M * M ^ 3 :=
          mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) hv 3) (by positivity) hM
      _ = M ^ 4 := by ring
  have h5 : ‖v ^ 4‖ ≤ M ^ 4 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hv 4
  calc ‖u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4‖
      ≤ ‖u ^ 4‖ + ‖u ^ 3 * v‖ + ‖u ^ 2 * v ^ 2‖ + ‖u * v ^ 3‖ + ‖v ^ 4‖ := by
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ 5 * M ^ 4 := by linarith

/-- `R_w(n)` as a sum over arcs. -/
lemma Rw_arcs (X N P L n : ℕ) (hN : 0 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N) :
    Rw X N P L n = ∑ x ∈ Ix P L, ((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
      fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X ^ 5 *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n)) := by
  unfold Rw wt
  push_cast
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hp, -⟩ := mem_product.mp hx
  simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
  have hq : 0 < x.1.1 := hp.1.1.1
  have hqN := hdiv _ hp.1.1.1 hp.1.1.2
  rw [sum_eq_single (ι N x.1.1 x.1.2 x.2)]
  · rw [if_pos rfl, fQ_ι N _ _ _ hN hq hqN, e_ι N _ _ _ hN hq hqN]
    push_cast; ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj)]; simp
  · intro h
    exact absurd (mem_range.mpr (ι_lt N _ _ _ hN)) h

/-- **Main term.** `|R_w(n) − 𝔖_P(n)·J(n)| ≤ #Fr·(2L/N)·5X⁴·err`. -/
theorem Rw_main (X N P L n : ℕ) (hN : 0 < N) (hL : 0 < L) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N) :
    ‖Rw X N P L n - SS P n * Jw 5 X N L n‖ ≤
      (Fr P).card * (2 * (L : ℝ) / N) * (5 * (X : ℝ) ^ 4 * errB X N P L) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hprod : SS P n * Jw 5 X N L n = ∑ x ∈ Ix P L, ((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
      (Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) X) ^ 5 *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n)) := by
    rw [SS, Jw, sum_mul, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have he : e (-((p.2 : ℝ) / p.1 * n)) * e (-((m : ℝ) / N * n)) =
        e (-(((p.2 : ℝ) / p.1 + (m : ℝ) / N) * n)) := by rw [← e_add]; congr 1; ring
    rw [← he]; ring
  rw [Rw_arcs X N P L n hN hdiv, hprod, ← sum_sub_distrib]
  have herr0 : 0 ≤ errB X N P L := by unfold errB; positivity
  have hterm : ∀ x ∈ Ix P L, ‖((cnt L x.2 : ℂ) / ((N : ℂ) * L)) *
      fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X ^ 5 *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n)) -
      ((cnt L x.2 : ℂ) / ((N : ℂ) * L)) * (Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) X) ^ 5 *
        e (-(((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) * n))‖ ≤
      (cnt L x.2 : ℝ) / (N * L) * (5 * (X : ℝ) ^ 4 * errB X N P L) := by
    intro x hx
    obtain ⟨hp, hm⟩ := mem_product.mp hx
    have hm' : |x.2| < L := abs_lt.mpr (mem_Ioo.mp hm)
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
    have hap := near_rational X x.1.1 hp.1.1.1 (x.1.2 : ℤ) ((x.2 : ℝ) / N)
    simp only [Int.cast_natCast] at hap
    have hS := norm_Scomp_le x.1.1 hp.1.1.1 x.1.2
    have hu : ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X‖ ≤ X := norm_fQ_le _ _
    have hv : ‖Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) X‖ ≤ X := by
      rw [norm_mul]
      calc ‖Scomp x.1.1 x.1.2‖ * ‖fQ ((x.2 : ℝ) / N) X‖ ≤ 1 * X :=
            mul_le_mul hS (norm_fQ_le _ _) (norm_nonneg _) (by norm_num)
        _ = X := one_mul _
    have h5 := pow5_sub _ _ X hu hv
    -- the approximation error is at most errB
    have hE : ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X - Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) X‖
        ≤ errB X N P L := by
      have := arc_point X N P L x.1.1 x.1.2 x.2 hN hp.1.1.1 hp.1.1.2 hm'
      refine le_trans hap ?_
      unfold errB
      have hqP : (x.1.1 : ℝ) ≤ P := by exact_mod_cast hp.1.1.2
      have hβ : |(x.2 : ℝ) / N| ≤ (L : ℝ) / N := by
        rw [abs_div, abs_of_pos hNr]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hm'.le) hNr.le
      have hL' : ((6 * x.1.1 * (X / (6 * x.1.1) + 1) : ℕ) : ℝ) ≤ (X : ℝ) + 6 * P := by
        have h1 := Nat.mul_div_le X (6 * x.1.1)
        have : 6 * x.1.1 * (X / (6 * x.1.1) + 1) ≤ X + 6 * x.1.1 := by rw [Nat.mul_add, mul_one]; omega
        have : ((6 * x.1.1 * (X / (6 * x.1.1) + 1) : ℕ) : ℝ) ≤ (X : ℝ) + 6 * x.1.1 := by exact_mod_cast this
        linarith
      have h3 : ((6 * x.1.1 * (X / (6 * x.1.1) + 1) : ℕ) : ℝ) ^ 3 ≤ ((X : ℝ) + 6 * P) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hL' 3
      have : Real.pi * |(x.2 : ℝ) / N| * (6 * x.1.1) * ((6 * x.1.1 * (X / (6 * x.1.1) + 1) : ℕ) : ℝ) ^ 3
          ≤ Real.pi * ((L : ℝ) / N) * (6 * P) * ((X : ℝ) + 6 * P) ^ 3 := by gcongr
      linarith
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_e, mul_one]
    have hc : ‖((cnt L x.2 : ℂ) / ((N : ℂ) * L))‖ = (cnt L x.2 : ℝ) / (N * L) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    rw [hc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc _ ≤ 5 * (X : ℝ) ^ 4 * ‖fQ ((x.1.2 : ℝ) / x.1.1 + (x.2 : ℝ) / N) X -
          Scomp x.1.1 x.1.2 * fQ ((x.2 : ℝ) / N) X‖ := h5
      _ ≤ 5 * (X : ℝ) ^ 4 * errB X N P L := mul_le_mul_of_nonneg_left hE (by positivity)
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum hterm) ?_)
  rw [← sum_mul, sum_product]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hm : ∀ p ∈ Fr P, ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L m : ℝ) / (N * L) ≤ 2 * (L : ℝ) / N := by
    intro p _
    calc ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L m : ℝ) / (N * L) ≤ ∑ _m ∈ Ioo (-(L : ℤ)) L, (L : ℝ) / (N * L) :=
          sum_le_sum fun m _ => div_le_div_of_nonneg_right (by exact_mod_cast cnt_le L m) (by positivity)
      _ = ((Ioo (-(L : ℤ)) L).card : ℝ) * ((L : ℝ) / (N * L)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * ((L : ℝ) / (N * L)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Int.card_Ioo]
          have : ((L : ℤ) - -(L : ℤ) - 1).toNat ≤ 2 * L := by omega
          exact_mod_cast this
      _ = 2 * (L : ℝ) / N := by field_simp
  calc ∑ p ∈ Fr P, ∑ m ∈ Ioo (-(L : ℤ)) L, (cnt L (p, m).2 : ℝ) / (N * L)
      ≤ ∑ _p ∈ Fr P, 2 * (L : ℝ) / N := sum_le_sum hm
    _ = (Fr P).card * (2 * (L : ℝ) / N) := by rw [sum_const, nsmul_eq_mul]

end Weyl

#print axioms Weyl.Rw_main
