import Proofs.Assembly6

/-!
# Almost every natural number is a sum of five tetrahedral numbers

**Theorem.** The proportion of `n < N` that are *not* sums of at most five tetrahedral numbers
tends to `0`.

Proof: the circle method (files `Weyl` … `Assembly6`). In each window `[20t¹⁴⁴, 280t¹⁴⁴)` the
number of `n` with `r₅(n) = 0` (no representation `n = Q(x₁)+⋯+Q(x₅)`, `1 ≤ xᵢ ≤ 12t⁴⁸`) is
`≤ ε·t¹⁴⁴` for `t` large (`Weyl.window_five`). Windows cover every block `[Y, 1.2Y)`, and blocks
add up to the density statement.
-/

set_option linter.mathlibStandardSet false

namespace Tetrahedral

open Simplex Finset

/-- A representation counted by `r₅` gives a sum of at most five tetrahedral numbers. -/
lemma sum5_of_rs (X n : ℕ) (h : Weyl.rs 5 X (n : ℤ) ≠ 0) : SumOfAtMost 3 5 n := by
  unfold Weyl.rs at h
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp h
  obtain ⟨hxB, hxs⟩ := mem_filter.mp hx
  have hpos : ∀ i, 0 ≤ x i := by
    intro i
    have := (Fintype.mem_piFinset.mp hxB) i
    have := (mem_Icc.mp this).1
    omega
  have := sumOfAtMost_of_tets (List.ofFn fun i => (x i).toNat) n ?_
  · simpa using this
  rw [List.map_ofFn, List.sum_ofFn]
  have : ((∑ i, (tet ∘ fun i => (x i).toNat) i : ℕ) : ℤ) = n := by
    push_cast
    rw [← hxs]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp]
    rw [Weyl.tet_eq_Q, Int.toNat_of_nonneg (hpos i)]
  exact_mod_cast this

/-- `(t+1)¹⁴⁴ ≤ 8·t¹⁴⁴` for `t ≥ 72`. -/
lemma succ_pow_le (t : ℕ) (ht : 72 ≤ t) : (t + 1) ^ 144 ≤ 8 * t ^ 144 := by
  have htr : (72 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : ((t : ℝ) + 1) ^ 144 = (t : ℝ) ^ 144 * (1 + 1 / t) ^ 144 := by
    rw [← mul_pow]; congr 1; field_simp
  have h2 : (1 + 1 / (t : ℝ)) ^ 144 ≤ Real.exp 2 := by
    have : 1 + 1 / (t : ℝ) ≤ Real.exp (1 / t) := by
      have := Real.add_one_le_exp (1 / (t : ℝ)); linarith
    calc (1 + 1 / (t : ℝ)) ^ 144 ≤ Real.exp (1 / t) ^ 144 :=
          pow_le_pow_left₀ (by positivity) this 144
      _ = Real.exp (144 * (1 / t)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_iff₀ ht0]; linarith
  have h3 : Real.exp 2 < 8 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have h0 := Real.exp_pos 1
    have hlt : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
      mul_lt_mul'' this this h0.le h0.le
    rw [sq]; norm_num at hlt ⊢; linarith
  have : ((t : ℝ) + 1) ^ 144 ≤ 8 * (t : ℝ) ^ 144 := by
    have h0 : (0 : ℝ) ≤ (t : ℝ) ^ 144 := by positivity
    calc ((t : ℝ) + 1) ^ 144 = (t : ℝ) ^ 144 * (1 + 1 / t) ^ 144 := h1
      _ ≤ (t : ℝ) ^ 144 * 8 := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 8 * (t : ℝ) ^ 144 := by ring
  exact_mod_cast this

theorem block_five (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y ≥ Y0, ∀ L : ℕ, 5 * L ≤ Y →
    (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 5 n} : ℝ) ≤ ε * Y := by
  obtain ⟨t0, ht0⟩ := Weyl.window_five (20 * ε) (by positivity)
  set t1 := max t0 72
  refine ⟨20 * (t1 + 1) ^ 144, fun Y hY L hL => ?_⟩
  have hex : ∃ t, Y < 20 * (t + 1) ^ 144 := ⟨Y, by
    have : Y + 1 ≤ (Y + 1) ^ 144 := Nat.le_self_pow (by norm_num) _
    omega⟩
  classical
  set t := Nat.find hex with htd
  have htY : Y < 20 * (t + 1) ^ 144 := Nat.find_spec hex
  have ht1 : t1 < t := by
    by_contra h
    push Not at h
    have : (t + 1) ^ 144 ≤ (t1 + 1) ^ 144 := Nat.pow_le_pow_left (by omega) _
    omega
  have hlow : 20 * t ^ 144 ≤ Y := by
    have hmin := Nat.find_min hex (show t - 1 < t by omega)
    push Not at hmin
    rwa [show t - 1 + 1 = t by omega] at hmin
  have hupp : Y + L ≤ 20 * t ^ 144 + 260 * t ^ 144 := by
    have := succ_pow_le t (by omega)
    omega
  have hsub : {n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 5 n} ⊆
      {n ∈ Ico (20 * t ^ 144) (20 * t ^ 144 + 260 * t ^ 144) | Weyl.rs 5 (Weyl.XX t) (n : ℕ) = 0} := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    rw [mem_Ico] at hn1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    by_contra h
    exact hn2 (sum5_of_rs _ n h)
  have h1 := ht0 t (by omega)
  have h2 : (#{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 5 n} : ℝ) ≤
      #{n ∈ Ico (20 * t ^ 144) (20 * t ^ 144 + 260 * t ^ 144) |
        Weyl.rs 5 (Weyl.XX t) (n : ℕ) = 0} := by exact_mod_cast card_le_card hsub
  have h3 : (20 : ℝ) * (t : ℝ) ^ 144 ≤ Y := by exact_mod_cast hlow
  have h4 := mul_le_mul_of_nonneg_left h3 hε.le
  have e : ε * (20 * (t : ℝ) ^ 144) = 20 * ε * (t : ℝ) ^ 144 := by ring
  linarith

/-- **Almost every natural number is a sum of at most five tetrahedral numbers.** -/
theorem almost_all_five (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N ≥ N0,
    (#{n ∈ range N | ¬ SumOfAtMost 3 5 n} : ℝ) ≤ ε * N := by
  obtain ⟨Y0, hY0⟩ := block_five (ε / 14) (by positivity)
  set C : ℝ := 2 * Y0 + 100 with hC
  have claim : ∀ N : ℕ, (#{n ∈ range N | ¬ SumOfAtMost 3 5 n} : ℝ) ≤ C + 6 * (ε / 14) * N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have htriv : (#{n ∈ range N | ¬ SumOfAtMost 3 5 n} : ℝ) ≤ N := by
        have := card_le_card (filter_subset (fun n => ¬ SumOfAtMost 3 5 n) (range N))
        rw [card_range] at this
        exact_mod_cast this
      have hεN : (0 : ℝ) ≤ 6 * (ε / 14) * N := by positivity
      set L := N / 6 with hLd
      set Y := N - L with hYd
      by_cases hsmall : Y < Y0 ∨ N < 100
      · have : (N : ℝ) ≤ C := by
          rw [hC]
          rcases hsmall with h | h
          · have : N ≤ 2 * Y0 := by omega
            have : (N : ℝ) ≤ 2 * Y0 := by exact_mod_cast this
            linarith
          · have : (N : ℝ) < 100 := by exact_mod_cast h
            have : (0 : ℝ) ≤ Y0 := Nat.cast_nonneg _
            linarith
        linarith
      · push Not at hsmall
        obtain ⟨hY, hN⟩ := hsmall
        have hYN : Y < N := by omega
        have hsplit : range N = range Y ∪ Ico Y (Y + L) := by
          ext n; simp only [mem_union, mem_range, mem_Ico]; omega
        have hcount : #{n ∈ range N | ¬ SumOfAtMost 3 5 n} ≤
            #{n ∈ range Y | ¬ SumOfAtMost 3 5 n} + #{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 5 n} := by
          rw [hsplit, filter_union]; exact card_union_le _ _
        have h1 := ih Y hYN
        have h2 := hY0 Y hY L (by omega)
        have h3 : (7 * Y : ℝ) ≤ 6 * N := by
          have : 7 * Y ≤ 6 * N := by omega
          exact_mod_cast this
        have hc : (#{n ∈ range N | ¬ SumOfAtMost 3 5 n} : ℝ) ≤
            #{n ∈ range Y | ¬ SumOfAtMost 3 5 n} + #{n ∈ Ico Y (Y + L) | ¬ SumOfAtMost 3 5 n} := by
          exact_mod_cast hcount
        have hε' : (0 : ℝ) ≤ ε / 14 := by positivity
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

#print axioms Tetrahedral.almost_all_five
