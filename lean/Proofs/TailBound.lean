import Proofs.SeriesVariance

/-!
# Singular series: the tail `∑_{q > Q₁} ∑_a |S(q, a)|¹⁰` is small

* `|S(q, a)|⁴ ≤ C_s·q^{1/10}/q` (Weyl over one period, the divisor bound with `m = 40`, and
  `log q ≤ 20·q^{1/20}`);
* so `q·|S(q, a)|¹⁰ ≤ C_s^{5/2}·q^{−5/4}`, which is summable; its tails tend to `0`.
-/

namespace Weyl

open Complex Finset

/-- The divisor-bound constant for `m = 40`. -/
noncomputable def C40 : ℝ := (((Nat.factorial 40) * 2 ^ 40) ^ (2 ^ 40) : ℕ)

lemma C40_pos : 0 < C40 := by unfold C40; positivity

/-- `τ(n) ≤ (C₄₀·n)^{1/40}`. -/
lemma tau_le (n : ℕ) (hn : n ≠ 0) : (n.divisors.card : ℝ) ≤ (C40 * n) ^ ((1 : ℝ) / 40) := by
  have h := Divisor.divisor_bound 40 n hn
  have h' : ((n.divisors.card : ℝ)) ^ 40 ≤ C40 * n := by
    unfold C40; exact_mod_cast h
  have e : ((n.divisors.card : ℝ) ^ 40) ^ ((1 : ℝ) / 40) = n.divisors.card := by
    rw [show ((1 : ℝ) / 40) = ((40 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  rw [← e]
  exact Real.rpow_le_rpow (by positivity) h' (by norm_num)

/-- The constant in the complete-sum bound. -/
noncomputable def Cs : ℝ := 13 / 1296 * (156 + 8436 * (36 * C40) ^ ((1 : ℝ) / 40))

lemma Cs_pos : 0 < Cs := by unfold Cs; have := C40_pos; positivity

/-- **Power bound for complete sums.** `|S(q, a)|⁴ ≤ C_s·q^{1/10}/q`. -/
theorem S4_bound (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    ‖Scomp q a‖ ^ 4 ≤ Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set D : ℝ := (C40 * (36 * (q : ℝ) ^ 2)) ^ ((1 : ℝ) / 40)
  have hD0 : 0 ≤ D := Real.rpow_nonneg (mul_nonneg C40_pos.le (by positivity)) _
  have hD : ∀ n ∈ range ((6 * q) ^ 2), ((n + 1).divisors.card : ℝ) ≤ D := by
    intro n hn
    refine le_trans (tau_le (n + 1) (by omega)) (Real.rpow_le_rpow
      (mul_nonneg C40_pos.le (by positivity)) ?_ (by norm_num))
    have : n + 1 ≤ 36 * q ^ 2 := by have := mem_range.mp hn; nlinarith
    have : ((n + 1 : ℕ) : ℝ) ≤ 36 * (q : ℝ) ^ 2 := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_left this C40_pos.le
  have hS := Scomp_bound q hq a hcop D hD0 hD
  refine le_trans hS ?_
  -- simplify the Weyl expression
  have hlog0 : 0 ≤ Real.log q := Real.log_nonneg hqr
  have hlog : Real.log q ≤ 20 * (q : ℝ) ^ ((1 : ℝ) / 20) := by
    have := Real.log_le_rpow_div (x := (q : ℝ)) (ε := 1 / 20) hq0.le (by norm_num)
    linarith
  have hq20 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hqr (by norm_num)
  have hDq : D = (36 * C40) ^ ((1 : ℝ) / 40) * (q : ℝ) ^ ((1 : ℝ) / 20) := by
    simp only [D]
    rw [show C40 * (36 * (q : ℝ) ^ 2) = (36 * C40) * (q : ℝ) ^ 2 by ring,
      Real.mul_rpow (mul_nonneg (by norm_num) C40_pos.le) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
  set c1 := (36 * C40) ^ ((1 : ℝ) / 40)
  have hc1 : 0 ≤ c1 := Real.rpow_nonneg (mul_nonneg (by norm_num) C40_pos.le) _
  have hq10 : (q : ℝ) ^ ((1 : ℝ) / 20) * (q : ℝ) ^ ((1 : ℝ) / 20) = (q : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hq0]; norm_num
  have hDlog : D * (37 + Real.log q) ≤ 57 * c1 * (q : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hDq, ← hq10]
    have : 37 + Real.log q ≤ 57 * (q : ℝ) ^ ((1 : ℝ) / 20) := by linarith
    calc c1 * (q : ℝ) ^ ((1 : ℝ) / 20) * (37 + Real.log q)
        ≤ c1 * (q : ℝ) ^ ((1 : ℝ) / 20) * (57 * (q : ℝ) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hq110 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hqr (by norm_num)
  have hW : ((2 * ((6 * q : ℕ) : ℝ) + 1) * ((4 * ((6 * q : ℕ) : ℝ) + 2) * ((6 * q : ℕ) : ℝ) +
      4 * D * ((((6 * q : ℕ) : ℝ) ^ 2 / q + 1) * (6 * ((6 * q : ℕ) : ℝ) + q * (1 + Real.log q)))))
      ≤ 13 * (q : ℝ) ^ 3 * (156 + 148 * (D * (37 + Real.log q))) := by
    push_cast
    have e1 : ((6 * (q : ℝ)) ^ 2 / q + 1) * (6 * (6 * q) + q * (1 + Real.log q)) =
        (36 * q + 1) * (q * (37 + Real.log q)) := by field_simp; ring
    rw [e1]
    have h1 : 2 * (6 * (q : ℝ)) + 1 ≤ 13 * q := by linarith
    have h2 : (4 * (6 * (q : ℝ)) + 2) * (6 * q) ≤ 156 * q ^ 2 := by nlinarith
    have h3 : (36 * (q : ℝ) + 1) ≤ 37 * q := by linarith
    have hDl : 0 ≤ D * (37 + Real.log q) := by positivity
    have h4 : 4 * D * ((36 * q + 1) * (q * (37 + Real.log q))) ≤ 148 * q ^ 2 * (D * (37 + Real.log q)) := by
      have : (36 * (q : ℝ) + 1) * q ≤ 37 * q ^ 2 := by nlinarith
      nlinarith
    calc (2 * (6 * (q : ℝ)) + 1) * ((4 * (6 * q) + 2) * (6 * q) +
          4 * D * ((36 * q + 1) * (q * (37 + Real.log q))))
        ≤ (13 * q) * (156 * q ^ 2 + 148 * q ^ 2 * (D * (37 + Real.log q))) :=
          mul_le_mul h1 (add_le_add h2 h4) (by positivity) (by positivity)
      _ = 13 * (q : ℝ) ^ 3 * (156 + 148 * (D * (37 + Real.log q))) := by ring
  have hden : ((6 * q : ℕ) : ℝ) ^ 4 = 1296 * (q : ℝ) ^ 4 := by push_cast; ring
  rw [hden, div_le_iff₀ (by positivity)]
  calc _ ≤ 13 * (q : ℝ) ^ 3 * (156 + 148 * (D * (37 + Real.log q))) := hW
    _ ≤ 13 * (q : ℝ) ^ 3 * (156 * (q : ℝ) ^ ((1 : ℝ) / 10) + 148 * (57 * c1 * (q : ℝ) ^ ((1 : ℝ) / 10))) := by
        gcongr
        nlinarith
    _ = Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q) * (1296 * (q : ℝ) ^ 4) := by
        simp only [Cs, c1]; field_simp; ring

/-- The summand of the tail: `g(q) = C_s^{5/2}·q^{−5/4}`. -/
noncomputable def gq (q : ℕ) : ℝ := Cs ^ ((5 : ℝ) / 2) * ((q : ℝ) ^ ((5 : ℝ) / 4))⁻¹

lemma gq_summable : Summable gq := by
  unfold gq
  exact (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _

lemma gq_nonneg (q : ℕ) : 0 ≤ gq q := by unfold gq; have := Cs_pos; positivity

/-- `q·|S(q, a)|¹⁰ ≤ g(q)`. -/
theorem S10_bound (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    (q : ℝ) * ‖Scomp q a‖ ^ 10 ≤ gq q := by
  have h4 := S4_bound q hq a hcop
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hS0 : 0 ≤ ‖Scomp q a‖ := norm_nonneg _
  have e10 : ‖Scomp q a‖ ^ 10 = (‖Scomp q a‖ ^ 4) ^ ((5 : ℝ) / 2) := by
    rw [show ‖Scomp q a‖ ^ 4 = ‖Scomp q a‖ ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_mul hS0, show ((4 : ℕ) : ℝ) * (5 / 2) = ((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [e10]
  have h52 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  have hpow : (q : ℝ) * (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ ((5 : ℝ) / 2) = gq q := by
    unfold gq
    rw [Real.mul_rpow Cs_pos.le (by positivity), ← Real.rpow_sub_one hqr.ne',
      ← Real.rpow_mul hqr.le, ← Real.rpow_neg hqr.le]
    rw [mul_left_comm, ← Real.rpow_one_add' hqr.le (by norm_num)]
    norm_num
  rw [← hpow]
  exact mul_le_mul_of_nonneg_left h52 hqr.le

/-- **The tail is small:** for every `η > 0` there is `Q₁` with `∑_{Q₁ < q ≤ P} g(q) ≤ η` for all `P`. -/
theorem tail_small (η : ℝ) (hη : 0 < η) : ∃ Q₁ : ℕ, ∀ P : ℕ, ∑ q ∈ Ioc Q₁ P, gq q ≤ η := by
  have ht := tendsto_sum_nat_add gq
  obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  refine ⟨i, fun P => ?_⟩
  have hsum : Summable (fun k => gq (k + (i + 1))) := (summable_nat_add_iff (i + 1)).mpr gq_summable
  have hsub : ∑ q ∈ Ioc i P, gq q = ∑ k ∈ range (P - i), gq (k + (i + 1)) := by
    rw [show Ioc i P = (range (P - i)).image (fun k => k + (i + 1)) by
      ext q; simp only [mem_Ioc, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨q - (i + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega, sum_image (fun a _ b _ h => by simpa using h)]
  rw [hsub]
  have hle := hsum.sum_le_tsum (range (P - i)) (fun k _ => gq_nonneg _)
  have h1 := hi (i + 1) (by omega)
  have h2 : ∑' k, gq (k + (i + 1)) ≤ ∑' k, gq (k + i) := by
    have hs2 : Summable (fun k => gq (k + i)) := (summable_nat_add_iff i).mpr gq_summable
    rw [hs2.tsum_eq_zero_add]
    have : ∑' k, gq (k + 1 + i) = ∑' k, gq (k + (i + 1)) := by congr 1; ext k; ring_nf
    rw [this]; linarith [gq_nonneg (0 + i)]
  linarith

end Weyl

#print axioms Weyl.tail_small
#print axioms Weyl.S10_bound
