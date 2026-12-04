import Proofs.MixedMoment

/-!
# A general arc majorant

For weights `W q m ≥ 0` (denominator `q ≤ Qm`, offset `|m| ≤ L_q`) let

  V(j) = ∑_{q ≤ Qm} ∑_{a < q} ∑_{|m| ≤ L_q, j ≡ a(N/q) + m (mod N)} W(q, m).

All residues `a` are used, so `∑_{j<N} V(j)·|f_B(j/N)|⁴ ≤ ∑_q q·#{z : q ∣ W(z)}·∑_m W(q, m)`.
-/

namespace Weyl

open Finset

noncomputable def Vgen (N Qm : ℕ) (Lf : ℕ → ℕ) (Wt : ℕ → ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ q ∈ Icc 1 Qm, ∑ a ∈ range q, ∑ m ∈ Icc (-(Lf q : ℤ)) (Lf q),
    if j ≡ a * (N / q : ℕ) + m [ZMOD N] then Wt q m else 0

lemma Vgen_ge (N Qm : ℕ) (Lf : ℕ → ℕ) (Wt : ℕ → ℤ → ℝ) (hW : ∀ q m, 0 ≤ Wt q m) (j : ℤ)
    (q a : ℕ) (m : ℤ) (hq : q ∈ Icc 1 Qm) (ha : a ∈ range q) (hm : m ∈ Icc (-(Lf q : ℤ)) (Lf q))
    (hj : j ≡ a * (N / q : ℕ) + m [ZMOD N]) : Wt q m ≤ Vgen N Qm Lf Wt j := by
  have h0 : ∀ (q a : ℕ) (m : ℤ), 0 ≤ (if j ≡ a * (N / q : ℕ) + m [ZMOD N] then Wt q m else 0) := by
    intro q a m; split_ifs; exacts [hW q m, le_refl _]
  unfold Vgen
  calc Wt q m = (if j ≡ a * (N / q : ℕ) + m [ZMOD N] then Wt q m else 0) := by rw [if_pos hj]
    _ ≤ ∑ m' ∈ Icc (-(Lf q : ℤ)) (Lf q), (if j ≡ a * (N / q : ℕ) + m' [ZMOD N] then Wt q m' else 0) :=
        single_le_sum (fun m' _ => h0 q a m') hm
    _ ≤ ∑ a' ∈ range q, ∑ m' ∈ Icc (-(Lf q : ℤ)) (Lf q),
          (if j ≡ ((a' : ℕ) : ℤ) * (N / q : ℕ) + m' [ZMOD N] then Wt q m' else 0) :=
        single_le_sum (f := fun (a' : ℕ) => ∑ m' ∈ Icc (-(Lf q : ℤ)) (Lf q),
          (if j ≡ ((a' : ℕ) : ℤ) * (N / q : ℕ) + m' [ZMOD N] then Wt q m' else 0))
          (fun a' _ => sum_nonneg fun m' _ => h0 q a' m') ha
    _ ≤ _ := single_le_sum (f := fun (q' : ℕ) => ∑ a' ∈ range q', ∑ m' ∈ Icc (-(Lf q' : ℤ)) (Lf q'),
          (if j ≡ ((a' : ℕ) : ℤ) * (N / q' : ℕ) + m' [ZMOD N] then Wt q' m' else 0))
          (fun q' _ => sum_nonneg fun a' _ => sum_nonneg fun m' _ => h0 q' a' m') hq

lemma per_q_gen (N R q n L : ℕ) (hN0 : 0 < N) (hq1 : 1 ≤ q) (hn : N = q * n)
    (w : ℤ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ j ∈ range N, (∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L,
      (if (j : ℤ) ≡ a * (N / q : ℕ) + m [ZMOD N] then w m else 0)) * ‖fQ ((j : ℝ) / N) R‖ ^ 4 ≤
      q * (∑ m ∈ Icc (-(L : ℤ)) L, w m) * cntW R q := by
  set g : ℤ → ℝ := fun c => ‖fQ ((c : ℝ) / N) R‖ ^ 4
  have hg : ∀ x k : ℤ, g (x + k * N) = g x := by
    intro x k
    simp only [g]
    have hNr : (N : ℝ) ≠ 0 := by positivity
    rw [show ((x + k * N : ℤ) : ℝ) / N = (x : ℝ) / N + k by push_cast; field_simp, fQ_add_int]
  have hnq : N / q = n := by rw [hn]; exact Nat.mul_div_cancel_left n (by omega)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h; rw [show n = 0 by exact_mod_cast h] at hn; omega
  set T : ℕ → ℤ → ℕ → ℝ := fun a m j =>
    (if (j : ℤ) ≡ a * (N / q : ℕ) + m [ZMOD N] then w m else 0)
  have hinner : ∀ (a : ℕ) (m : ℤ), ∑ j ∈ range N, T a m j * g j =
      w m * ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 := by
    intro a m
    have : ∀ j ∈ range N, T a m j * g j = w m *
        (if (j : ℤ) ≡ a * (N / q : ℕ) + m [ZMOD N] then g j else 0) := by
      intro j _; simp only [T]; split_ifs <;> ring
    have harg : (((a : ℤ) * ((N / q : ℕ) : ℤ) + m : ℤ) : ℝ) / N = (a : ℝ) / q + (m : ℝ) / N := by
      rw [hnq]
      have hN' : (N : ℝ) = q * n := by rw [hn]; push_cast; ring
      push_cast; rw [hN']; field_simp
    rw [sum_congr rfl this, ← mul_sum, sum_cong_eq N hN0 _ g hg]
    simp only [g]; rw [harg]
  calc ∑ j ∈ range N, (∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, T a m j) * g j
      = ∑ j ∈ range N, ∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, T a m j * g j := by
        simp only [sum_mul]
    _ = ∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, ∑ j ∈ range N, T a m j * g j := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, w m * ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 := by
        simp only [hinner]
    _ = ∑ m ∈ Icc (-(L : ℤ)) L, w m * ∑ a ∈ range q, ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ m ∈ Icc (-(L : ℤ)) L, w m * (q * cntW R q) := by
        refine sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_left (avg_a_le R q N (by omega) m) (hw m)
    _ = q * (∑ m ∈ Icc (-(L : ℤ)) L, w m) * cntW R q := by
        rw [mul_sum, sum_mul]; refine sum_congr rfl fun m _ => ?_; ring

/-- **Average of the general majorant.** -/
theorem sum_Vgen_le (N Qm R : ℕ) (Lf : ℕ → ℕ) (Wt : ℕ → ℤ → ℝ) (hW : ∀ q m, 0 ≤ Wt q m)
    (hN0 : 0 < N) (hdvd : ∀ q ∈ Icc 1 Qm, q ∣ N) :
    ∑ j ∈ range N, Vgen N Qm Lf Wt j * ‖fQ ((j : ℝ) / N) R‖ ^ 4 ≤
      ∑ q ∈ Icc 1 Qm, q * (∑ m ∈ Icc (-(Lf q : ℤ)) (Lf q), Wt q m) * cntW R q := by
  unfold Vgen
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨n, hn⟩ := hdvd q hq
  have := per_q_gen N R q n (Lf q) hN0 (mem_Icc.mp hq).1 hn (Wt q) (hW q)
  simp only [sum_mul] at this
  exact this

end Weyl

#print axioms Weyl.sum_Vgen_le
