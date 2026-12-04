import Proofs.FourWinFinal

/-!
# Almost every natural number is a sum of four tetrahedral numbers

**Theorem.** The proportion of `n < N` that are *not* sums of at most four tetrahedral numbers
tends to `0`.

Proof: the circle method with `r₄(n) = #{n = Q(x₁)+Q(x₂)+Q(y₁)+Q(y₂)}`, `t¹⁰ < xᵢ ≤ 2t¹⁰`,
`1 ≤ yᵢ ≤ t⁸` (files `FourMain` … `FourWinFinal`). In each window `[t³⁰, t³⁰ + t³⁰/3)` the
number of `n` with `r₄(n) = 0` is `≤ ε·t³⁰` for `t` large (`Weyl.window_four`). Windows cover
every block `[Y, 1.05Y)`, and blocks add up to the density statement.
-/

set_option linter.mathlibStandardSet false

namespace Tetrahedral

open Simplex Finset

/-- A representation counted by `r₄` gives a sum of at most four tetrahedral numbers. -/
lemma sum4_of_r4 (a₁ a₂ : ℤ) (R : ℕ) (ha : 1 ≤ a₁) (n : ℕ) (h : Weyl.r4 a₁ a₂ R (n : ℤ) ≠ 0) :
    SumOfAtMost 3 4 n := by
  unfold Weyl.r4 at h
  obtain ⟨z, hz⟩ := Finset.card_ne_zero.mp h
  obtain ⟨hzB, hzs⟩ := mem_filter.mp hz
  simp only [Weyl.Box4, Weyl.I, mem_product, mem_Icc] at hzB
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩ := hzB
  have := sumOfAtMost_of_tets [z.1.toNat, z.2.1.toNat, z.2.2.1.toNat, z.2.2.2.toNat] n ?_
  · simpa using this
  have e : (([z.1.toNat, z.2.1.toNat, z.2.2.1.toNat, z.2.2.2.toNat].map tet).sum : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    rw [Weyl.tet_eq_Q, Weyl.tet_eq_Q, Weyl.tet_eq_Q, Weyl.tet_eq_Q,
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), ← hzs]
    unfold Weyl.S4; ring
  exact_mod_cast e

/-- `5·(t+1)³⁰ ≤ 6·t³⁰` for `t ≥ 200`. -/
lemma succ_pow_le30 (t : ℕ) (ht : 200 ≤ t) : 5 * (t + 1) ^ 30 ≤ 6 * t ^ 30 := by
  have htr : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : ((t : ℝ) + 1) ^ 30 = (t : ℝ) ^ 30 * (1 + 1 / t) ^ 30 := by
    rw [← mul_pow]; congr 1; field_simp
  have hx0 : (0 : ℝ) < 30 / t := by positivity
  have hx1 : (30 : ℝ) / t ≤ 3 / 20 := by
    rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith
  have h2 : (1 + 1 / (t : ℝ)) ^ 30 ≤ Real.exp (30 / t) := by
    have : 1 + 1 / (t : ℝ) ≤ Real.exp (1 / t) := by
      have := Real.add_one_le_exp (1 / (t : ℝ)); linarith
    calc (1 + 1 / (t : ℝ)) ^ 30 ≤ Real.exp (1 / t) ^ 30 :=
          pow_le_pow_left₀ (by positivity) this 30
      _ = Real.exp (30 / t) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (30 / t) < 6 / 5 := by
    have := Real.exp_bound_div_one_sub_of_interval' hx0 (by linarith)
    have h4 : 1 / (1 - 30 / (t : ℝ)) ≤ 20 / 17 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have : 5 * ((t : ℝ) + 1) ^ 30 ≤ 6 * (t : ℝ) ^ 30 := by
    have h0 : (0 : ℝ) ≤ (t : ℝ) ^ 30 := by positivity
    rw [h1]
    have := mul_le_mul_of_nonneg_left (le_trans h2 h3.le) h0
    linarith
  exact_mod_cast this

theorem block_four (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y ≥ Y0, ∀ L : ℕ, 20 * L ≤ Y →
    (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 4 n} : ℝ) ≤ ε * Y := by
  obtain ⟨t0, ht0⟩ := Weyl.window_four ε hε
  set t1 := max t0 200
  refine ⟨(t1 + 1) ^ 30, fun Y hY L hL => ?_⟩
  have hex : ∃ t, Y < (t + 1) ^ 30 := ⟨Y, by
    have : Y + 1 ≤ (Y + 1) ^ 30 := Nat.le_self_pow (by norm_num) _
    omega⟩
  classical
  set t := Nat.find hex with htd
  have htY : Y < (t + 1) ^ 30 := Nat.find_spec hex
  have ht1 : t1 < t := by
    by_contra h
    push Not at h
    have : (t + 1) ^ 30 ≤ (t1 + 1) ^ 30 := Nat.pow_le_pow_left (by omega) _
    omega
  have hlow : t ^ 30 ≤ Y := by
    have hmin := Nat.find_min hex (show t - 1 < t by omega)
    push Not at hmin
    rwa [show t - 1 + 1 = t by omega] at hmin
  have hupp : Y + L ≤ t ^ 30 + t ^ 30 / 3 := by
    have := succ_pow_le30 t (by omega)
    have : 200 ≤ t ^ 30 := le_trans (by omega) (Nat.le_self_pow (show 30 ≠ 0 by norm_num) t)
    omega
  have hsub : {n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 4 n} ⊆
      {n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3) |
        Weyl.r4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) ((n : ℕ) : ℤ) = 0} := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    rw [mem_Ico] at hn1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    by_contra h
    exact hn2 (sum4_of_r4 _ _ _ (by exact_mod_cast (show 1 ≤ t ^ 10 + 1 by omega)) n h)
  have h1 := ht0 t (by omega)
  have h2 : (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 4 n} : ℝ) ≤
      #{n ∈ Ico (t ^ 30) (t ^ 30 + t ^ 30 / 3) |
        Weyl.r4 ((t ^ 10 + 1 : ℕ) : ℤ) ((2 * t ^ 10 : ℕ) : ℤ) (t ^ 8) ((n : ℕ) : ℤ) = 0} := by
    exact_mod_cast card_le_card hsub
  have h3 : ((t : ℝ)) ^ 30 ≤ Y := by exact_mod_cast hlow
  have h4 := mul_le_mul_of_nonneg_left h3 hε.le
  linarith

/-- **Almost every natural number is a sum of at most four tetrahedral numbers.** -/
theorem almost_all_four (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N ≥ N0,
    (#{n ∈ range N | ¬ SumOfAtMost 3 4 n} : ℝ) ≤ ε * N := by
  obtain ⟨Y0, hY0⟩ := block_four (ε / 42) (by positivity)
  set C : ℝ := 2 * Y0 + 1000 with hC
  have claim : ∀ N : ℕ, (#{n ∈ range N | ¬ SumOfAtMost 3 4 n} : ℝ) ≤ C + 21 * (ε / 42) * N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have htriv : (#{n ∈ range N | ¬ SumOfAtMost 3 4 n} : ℝ) ≤ N := by
        have := card_le_card (filter_subset (fun n => ¬ SumOfAtMost 3 4 n) (range N))
        rw [card_range] at this
        exact_mod_cast this
      have hεN : (0 : ℝ) ≤ 21 * (ε / 42) * N := by positivity
      set L := N / 21 with hLd
      set Y := N - L with hYd
      by_cases hsmall : Y < Y0 ∨ N < 1000
      · have : (N : ℝ) ≤ C := by
          rw [hC]
          rcases hsmall with h | h
          · have : N ≤ 2 * Y0 := by omega
            have : (N : ℝ) ≤ 2 * Y0 := by exact_mod_cast this
            linarith
          · have : (N : ℝ) < 1000 := by exact_mod_cast h
            have : (0 : ℝ) ≤ Y0 := Nat.cast_nonneg _
            linarith
        linarith
      · push Not at hsmall
        obtain ⟨hY, hN⟩ := hsmall
        have hYN : Y < N := by omega
        have hsplit : range N = range Y ∪ Ico Y (Y + L) := by
          ext n; simp only [mem_union, mem_range, mem_Ico]; omega
        have hcount : #{n ∈ range N | ¬ SumOfAtMost 3 4 n} ≤
            #{n ∈ range Y | ¬ SumOfAtMost 3 4 n} + #{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 4 n} := by
          rw [hsplit, filter_union]; exact card_union_le _ _
        have h1 := ih Y hYN
        have h2 := hY0 Y hY L (by omega)
        have h3 : (22 * Y : ℝ) ≤ 21 * N := by
          have : 22 * Y ≤ 21 * N := by omega
          exact_mod_cast this
        have hc : (#{n ∈ range N | ¬ SumOfAtMost 3 4 n} : ℝ) ≤
            #{n ∈ range Y | ¬ SumOfAtMost 3 4 n} + #{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 4 n} := by
          exact_mod_cast hcount
        have hε' : (0 : ℝ) ≤ ε / 42 := by positivity
        have h4 := mul_le_mul_of_nonneg_left h3 hε'
        linarith
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 2 * C / ε < N0 := exists_nat_gt _
  refine ⟨N0, fun N hN => ?_⟩
  have hNr : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := claim N
  have h2 : 2 * C < ε * N := by
    have := (div_lt_iff₀ hε).mp hN0
    have h5 := mul_le_mul_of_nonneg_left hNr hε.le
    linarith
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  linarith

end Tetrahedral

#print axioms Tetrahedral.sum4_of_r4
#print axioms Tetrahedral.block_four
#print axioms Tetrahedral.almost_all_four
