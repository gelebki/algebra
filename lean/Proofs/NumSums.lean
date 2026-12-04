import Mathlib

/-!
# Elementary sums: `∑ min(1, x²/m²) ≤ 3x + 2` and `∑ min(m², x⁴/m²) ≤ 3x³ + 2`
-/

namespace Weyl

open Finset

lemma tail_inv_sq (k M : ℕ) (hk : 1 ≤ k) : ∑ m ∈ Icc (k + 1) M, 1 / ((m : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
  have key : ∀ M, ∑ m ∈ Icc (k + 1) M, 1 / ((m : ℝ) ^ 2) ≤ 1 / (k : ℝ) - (if k < M then 1 / (M : ℝ) else 1 / (k : ℝ)) := by
    intro M
    induction M with
    | zero => split_ifs <;> simp
    | succ M ih =>
      by_cases hM : k + 1 ≤ M + 1
      · rw [sum_Icc_succ_top hM]
        have hM1 : (0 : ℝ) < M + 1 := by positivity
        by_cases hkM : k < M
        · rw [if_pos hkM] at ih
          rw [if_pos (by omega)]
          have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
          have : 1 / (((M + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
            push_cast
            rw [div_sub_div _ _ hMr.ne' hM1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        · have hkM' : k = M := by omega
          subst hkM'
          rw [if_neg (lt_irrefl _)] at ih
          rw [if_pos (by omega)]
          have hs : ∑ m ∈ Icc (k + 1) k, 1 / ((m : ℝ) ^ 2) = 0 := by
            rw [Icc_eq_empty (by omega)]; simp
          rw [hs, zero_add]
          have hkr : (0 : ℝ) < k := by exact_mod_cast hk
          push_cast
          rw [div_sub_div _ _ hkr.ne' hM1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      · rw [Icc_eq_empty (by omega)]
        rw [if_neg (by omega)]; simp
  have h := key M
  have : 0 ≤ (if k < M then 1 / (M : ℝ) else 1 / (k : ℝ)) := by split_ifs <;> positivity
  linarith


/-- `∑_{1..M} f = ∑_{1..k} f + ∑_{k+1..M} f` up to `≤`, for nonnegative `f`. -/
lemma sum_Icc_split_le (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (k M : ℕ) :
    ∑ m ∈ Icc 1 M, f m ≤ ∑ m ∈ Icc 1 k, f m + ∑ m ∈ Icc (k + 1) M, f m := by
  have hsub : Icc 1 M ⊆ Icc 1 k ∪ Icc (k + 1) M := by
    intro m hm; simp only [mem_Icc, mem_union] at hm ⊢; omega
  have hd : Disjoint (Icc 1 k) (Icc (k + 1) M) := by
    rw [disjoint_left]; intro a ha hb; simp only [mem_Icc] at ha hb; omega
  calc _ ≤ ∑ m ∈ Icc 1 k ∪ Icc (k + 1) M, f m := sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hf m
    _ = _ := sum_union hd

lemma sum_inv_sq_le_two (M : ℕ) : ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 ≤ 2 := by
  have h := sum_Icc_split_le (fun (m : ℕ) => 1 / (m : ℝ) ^ 2) (fun m => by positivity) 1 M
  have h2 := tail_inv_sq 1 M le_rfl
  have h1 : ∑ m ∈ Icc (1 : ℕ) 1, 1 / ((m : ℕ) : ℝ) ^ 2 = 1 := by simp
  rw [h1] at h; push_cast at h2; linarith

/-- `∑_{m=1}^{M} min(1, x²/m²) ≤ 3x + 2`. -/
lemma sum_min_sq (x : ℝ) (hx : 0 ≤ x) (M : ℕ) :
    ∑ m ∈ Icc 1 M, min 1 (x ^ 2 / (m : ℝ) ^ 2) ≤ 3 * x + 2 := by
  rcases lt_or_ge x 1 with h1 | h1
  · calc ∑ m ∈ Icc 1 M, min 1 (x ^ 2 / (m : ℝ) ^ 2) ≤ ∑ m ∈ Icc 1 M, x ^ 2 * (1 / (m : ℝ) ^ 2) :=
          sum_le_sum fun m _ => by rw [mul_one_div]; exact min_le_right _ _
      _ = x ^ 2 * ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ x ^ 2 * (1 + 1) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
          have := sum_inv_sq_le_two M; linarith
      _ ≤ 3 * x + 2 := by nlinarith
  · set k := ⌊x⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using h1)
    have hkx : (k : ℝ) ≤ x := Nat.floor_le hx
    have hxk : x < k + 1 := Nat.lt_floor_add_one x
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
    have hsplit : ∑ m ∈ Icc 1 M, min 1 (x ^ 2 / (m : ℝ) ^ 2) ≤
        ∑ m ∈ Icc 1 k, (1 : ℝ) + ∑ m ∈ Icc (k + 1) M, x ^ 2 * (1 / (m : ℝ) ^ 2) := by
      refine le_trans (sum_Icc_split_le (fun m => min 1 (x ^ 2 / (m : ℝ) ^ 2)) (fun m => by positivity) k M) ?_
      exact add_le_add (sum_le_sum fun m _ => min_le_left _ _)
        (sum_le_sum fun m _ => by rw [mul_one_div]; exact min_le_right _ _)
    have h2 : ∑ m ∈ Icc (k + 1) M, x ^ 2 * (1 / (m : ℝ) ^ 2) ≤ x ^ 2 / k := by
      rw [← mul_sum]
      have := tail_inv_sq k M hk1
      calc x ^ 2 * ∑ m ∈ Icc (k + 1) M, 1 / (m : ℝ) ^ 2 ≤ x ^ 2 * (1 / k) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg x)
        _ = x ^ 2 / k := by ring
    have h3 : x ^ 2 / k ≤ 2 * x := by
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hx2 : x ≤ 2 * k := by linarith
      rw [div_le_iff₀ hkr]; nlinarith [mul_le_mul_of_nonneg_left hx2 hx]
    have h4 : ∑ m ∈ Icc 1 k, (1 : ℝ) = k := by simp
    linarith

/-- `∑_{m=1}^{M} min(m², x⁴/m²) ≤ 3x³ + 2`. -/
lemma sum_min_sq' (x : ℝ) (hx : 0 ≤ x) (M : ℕ) :
    ∑ m ∈ Icc 1 M, min ((m : ℝ) ^ 2) (x ^ 4 / (m : ℝ) ^ 2) ≤ 3 * x ^ 3 + 2 := by
  rcases lt_or_ge x 1 with h1 | h1
  · calc ∑ m ∈ Icc 1 M, min ((m : ℝ) ^ 2) (x ^ 4 / (m : ℝ) ^ 2) ≤
          ∑ m ∈ Icc 1 M, x ^ 4 * (1 / (m : ℝ) ^ 2) :=
          sum_le_sum fun m _ => by rw [mul_one_div]; exact min_le_right _ _
      _ = x ^ 4 * ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ x ^ 4 * (1 + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := sum_inv_sq_le_two M; linarith
      _ ≤ 3 * x ^ 3 + 2 := by
          have : x ^ 4 ≤ 1 := pow_le_one₀ hx h1.le
          nlinarith [pow_nonneg hx 3]
  · set k := ⌊x⌋₊
    have hk1 : 1 ≤ k := Nat.le_floor (by simpa using h1)
    have hkx : (k : ℝ) ≤ x := Nat.floor_le hx
    have hxk : x < k + 1 := Nat.lt_floor_add_one x
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
    have hsplit : ∑ m ∈ Icc 1 M, min ((m : ℝ) ^ 2) (x ^ 4 / (m : ℝ) ^ 2) ≤
        ∑ m ∈ Icc 1 k, x ^ 2 + ∑ m ∈ Icc (k + 1) M, x ^ 4 * (1 / (m : ℝ) ^ 2) := by
      refine le_trans (sum_Icc_split_le (fun m => min ((m : ℝ) ^ 2) (x ^ 4 / (m : ℝ) ^ 2))
        (fun m => by positivity) k M) ?_
      apply add_le_add
      · refine sum_le_sum fun m hm => le_trans (min_le_left _ _) ?_
        have : (m : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hm).2
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      · exact sum_le_sum fun m _ => by rw [mul_one_div]; exact min_le_right _ _
    have h2 : ∑ m ∈ Icc (k + 1) M, x ^ 4 * (1 / (m : ℝ) ^ 2) ≤ x ^ 4 / k := by
      rw [← mul_sum]
      calc x ^ 4 * ∑ m ∈ Icc (k + 1) M, 1 / (m : ℝ) ^ 2 ≤ x ^ 4 * (1 / k) :=
            mul_le_mul_of_nonneg_left (tail_inv_sq k M hk1) (by positivity)
        _ = x ^ 4 / k := by ring
    have h3 : x ^ 4 / k ≤ 2 * x ^ 3 := by
      have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hx2 : x ≤ 2 * k := by linarith
      rw [div_le_iff₀ hkr]; nlinarith [mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx 3)]
    have h4 : ∑ m ∈ Icc 1 k, x ^ 2 = k * x ^ 2 := by simp
    have h5 : (k : ℝ) * x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    linarith

/-- Symmetric sums of even functions. -/
lemma sum_Icc_sym (f : ℕ → ℝ) (M : ℕ) :
    ∑ m ∈ Icc (-(M : ℤ)) M, f m.natAbs = f 0 + 2 * ∑ m ∈ Icc 1 M, f m := by
  have hsplit : Icc (-(M : ℤ)) M = (Icc (-(M : ℤ)) (-1) ∪ {0}) ∪ Icc 1 (M : ℤ) := by
    ext m; simp only [mem_union, mem_Icc, mem_singleton]; omega
  have hd1 : Disjoint (Icc (-(M : ℤ)) (-1)) {0} := by
    rw [disjoint_singleton_right]; simp
  have hd2 : Disjoint (Icc (-(M : ℤ)) (-1) ∪ {0}) (Icc 1 (M : ℤ)) := by
    rw [disjoint_union_left]; constructor
    · rw [disjoint_left]; intro a ha hb; simp only [mem_Icc] at ha hb; omega
    · rw [disjoint_singleton_left]; simp
  have hpos : ∑ m ∈ Icc 1 (M : ℤ), f m.natAbs = ∑ m ∈ Icc 1 M, f m := by
    refine sum_nbij' (fun m => m.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm; simp; omega
    · intro n _; simp
    · intro m hm; simp only [mem_Icc] at hm; congr 1; omega
  have hneg : ∑ m ∈ Icc (-(M : ℤ)) (-1), f m.natAbs = ∑ m ∈ Icc 1 (M : ℤ), f m.natAbs := by
    refine sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro m _; simp
    · intro m _; simp
    · intro m _; simp
  rw [hsplit, sum_union hd2, sum_union hd1, sum_singleton, hneg, hpos]
  simp; ring

end Weyl
