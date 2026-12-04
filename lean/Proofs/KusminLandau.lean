import Proofs.Hua

/-!
# The discrete Kusmin–Landau inequality

If `g : ℤ → ℝ` has monotone first differences `u(n) = g(n+1) − g(n)` with
`k + δ ≤ u(n) ≤ k + 1 − δ` on `[A, B)` (for an integer `k` and `0 < δ ≤ 1/2`), then

  ‖∑_{n=A}^{B} e(g n)‖ ≤ 2/δ.

Proof: with `c(u) = 1/(e(u) − 1) = −1/2 − (i/2)·cot(πu)` we have `e(g n) = c(u n)·(e(g(n+1)) − e(g n))`;
Abel summation, and `cot` is monotone on `(0, π)` so the variation of `c(u n)` telescopes.
-/

namespace Weyl

open Complex Finset

lemma e_eq_mk (t : ℝ) : e t = ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩ := by
  rw [e, mul_comm]
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

/-- `c(u) = −1/2 − (i/2)·cot(πu)`. -/
noncomputable def klc (u : ℝ) : ℂ :=
  ⟨-1 / 2, -(Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) / 2⟩

lemma klc_mul (u : ℝ) (hs : Real.sin (Real.pi * u) ≠ 0) : klc u * (e u - 1) = 1 := by
  simp only [klc]
  rw [e_eq_mk]
  have h2 : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
  rw [h2, Real.cos_two_mul, Real.sin_two_mul]
  set x := Real.pi * u
  have hsc := Real.sin_sq_add_cos_sq x
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    field_simp
    nlinarith [hsc]
  · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    field_simp
    linear_combination (-2 * Real.cos x) * hsc

lemma abel_id (c w : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), c k * (w (k + 1) - w k) =
      c n * w (n + 1) - c 0 * w 0 - ∑ k ∈ range n, (c (k + 1) - c k) * w (k + 1) := by
  induction n with
  | zero => simp [mul_sub]
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

lemma cot_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
    Real.cos y / Real.sin y ≤ Real.cos x / Real.sin x := by
  have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy
  rw [div_le_div_iff₀ sy sx]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := y - x) (by linarith) (by linarith)
  rw [Real.sin_sub] at this
  nlinarith

lemma sin_ge_two_delta (u δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ u) (h2 : u ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * u) := by
  have hf : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hnd : δ ≤ nd u := by unfold nd; rw [hf]; exact le_min h1 (by linarith)
  have hs := two_nd_le_abs_sin u
  have hpos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; nlinarith)
      (by have := Real.pi_pos; nlinarith)
  rw [abs_of_pos hpos] at hs
  linarith

lemma abs_cot_le (u δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ u) (h2 : u ≤ 1 - δ) :
    |Real.cos (Real.pi * u) / Real.sin (Real.pi * u)| ≤ 1 / (2 * δ) := by
  have hs := sin_ge_two_delta u δ hδ h1 h2
  rw [abs_div, abs_of_pos (show 0 < Real.sin (Real.pi * u) by linarith)]
  calc |Real.cos (Real.pi * u)| / Real.sin (Real.pi * u) ≤ 1 / Real.sin (Real.pi * u) := by
        gcongr
        · linarith
        · exact Real.abs_cos_le_one _
    _ ≤ 1 / (2 * δ) := by gcongr

lemma norm_klc_le (u δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ u) (h2 : u ≤ 1 - δ) :
    ‖klc u‖ ≤ 1 / 2 + 1 / (4 * δ) := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have := abs_cot_le u δ hδ h1 h2
  simp only [klc]
  have e1 : |(-1 : ℝ) / 2| = 1 / 2 := by norm_num [abs_div]
  have e2 : |-(Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) / 2| =
      |Real.cos (Real.pi * u) / Real.sin (Real.pi * u)| / 2 := by
    rw [abs_div, abs_neg]; norm_num
  rw [e1, e2]
  have : 1 / (2 * δ) / 2 = 1 / (4 * δ) := by field_simp; ring
  linarith

lemma norm_klc_sub_le (u v : ℝ) :
    ‖klc v - klc u‖ ≤ |Real.cos (Real.pi * v) / Real.sin (Real.pi * v) -
      Real.cos (Real.pi * u) / Real.sin (Real.pi * u)| / 2 := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [klc, Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add]
  rw [show -(Real.cos (Real.pi * v) / Real.sin (Real.pi * v)) / 2 -
      -(Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) / 2 =
      -((Real.cos (Real.pi * v) / Real.sin (Real.pi * v) -
      Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) / 2) by ring, abs_neg, abs_div]
  norm_num

/-- **Kusmin–Landau, ℕ-indexed.** -/
theorem kl_nat (φ : ℕ → ℝ) (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hu : ∀ k < n, δ ≤ φ (k + 1) - φ k ∧ φ (k + 1) - φ k ≤ 1 - δ)
    (hmono : (∀ k, k + 1 < n → φ (k + 1) - φ k ≤ φ (k + 2) - φ (k + 1)) ∨
      (∀ k, k + 1 < n → φ (k + 2) - φ (k + 1) ≤ φ (k + 1) - φ k)) :
    ‖∑ k ∈ range (n + 1), e (φ k)‖ ≤ 2 / δ := by
  have h2δ : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
  rcases n with _ | m
  · simp [norm_e]; linarith
  set v : ℕ → ℝ := fun k => φ (k + 1) - φ k
  set t : ℕ → ℝ := fun k => Real.cos (Real.pi * v k) / Real.sin (Real.pi * v k)
  set w : ℕ → ℂ := fun k => e (φ k)
  set c : ℕ → ℂ := fun k => klc (v k)
  have hs : ∀ k < m + 1, 2 * δ ≤ Real.sin (Real.pi * v k) := fun k hk =>
    sin_ge_two_delta (v k) δ hδ (hu k hk).1 (hu k hk).2
  have key : ∀ k < m + 1, w k = c k * (w (k + 1) - w k) := by
    intro k hk
    have hw : w (k + 1) = w k * e (v k) := by
      simp only [w, v]; rw [← e_add]; congr 1; ring
    rw [hw, show w k * e (v k) - w k = w k * (e (v k) - 1) by ring, mul_left_comm,
      klc_mul _ (by have := hs k hk; linarith), mul_one]
  have hsum : ∑ k ∈ range (m + 1 + 1), w k =
      c m * w (m + 1) - c 0 * w 0 - ∑ k ∈ range m, (c (k + 1) - c k) * w (k + 1) + w (m + 1) := by
    rw [sum_range_succ, ← abel_id]
    congr 1
    exact sum_congr rfl fun k hk => key k (mem_range.mp hk)
  have hw1 : ∀ k, ‖w k‖ = 1 := fun k => norm_e _
  have hcm := norm_klc_le (v m) δ hδ (hu m (by omega)).1 (hu m (by omega)).2
  have hc0 := norm_klc_le (v 0) δ hδ (hu 0 (by omega)).1 (hu 0 (by omega)).2
  have htm := abs_cot_le (v m) δ hδ (hu m (by omega)).1 (hu m (by omega)).2
  have ht0 := abs_cot_le (v 0) δ hδ (hu 0 (by omega)).1 (hu 0 (by omega)).2
  -- the variation of `c`
  have hvar : ∑ k ∈ range m, ‖c (k + 1) - c k‖ ≤ (|t m| + |t 0|) / 2 := by
    have hle : ∑ k ∈ range m, ‖c (k + 1) - c k‖ ≤ ∑ k ∈ range m, |t (k + 1) - t k| / 2 :=
      sum_le_sum fun k _ => norm_klc_sub_le _ _
    refine le_trans hle ?_
    rw [← sum_div]
    gcongr
    have hpi := Real.pi_pos
    have hx : ∀ k < m + 1, 0 < Real.pi * v k := fun k hk => by
      have := (hu k hk).1; nlinarith
    have hy : ∀ k < m + 1, Real.pi * v k < Real.pi := fun k hk => by
      have := (hu k hk).2; nlinarith
    rcases hmono with hm | hm
    · have hd : ∀ k ∈ range m, |t (k + 1) - t k| = -(t (k + 1) - t k) := by
        intro k hk
        have hk := mem_range.mp hk
        have := cot_anti (hx k (by omega)) (by have := hm k (by omega); simp only [v]; nlinarith)
          (hy (k + 1) (by omega))
        exact abs_of_nonpos (by simp only [t]; linarith)
      rw [sum_congr rfl hd, sum_neg_distrib, sum_range_sub]
      have := neg_abs_le (t m); have := le_abs_self (t 0); linarith
    · have hd : ∀ k ∈ range m, |t (k + 1) - t k| = t (k + 1) - t k := by
        intro k hk
        have hk := mem_range.mp hk
        have := cot_anti (hx (k + 1) (by omega))
          (by have := hm k (by omega); simp only [v]; nlinarith) (hy k (by omega))
        exact abs_of_nonneg (by simp only [t]; linarith)
      rw [sum_congr rfl hd, sum_range_sub]
      have := le_abs_self (t m); have := neg_abs_le (t 0); linarith
  have hsum' : ‖∑ k ∈ range (m + 1 + 1), e (φ k)‖ ≤
      ‖c m‖ + ‖c 0‖ + ∑ k ∈ range m, ‖c (k + 1) - c k‖ + 1 := by
    have : ∑ k ∈ range (m + 1 + 1), e (φ k) = ∑ k ∈ range (m + 1 + 1), w k := rfl
    rw [this, hsum]
    refine le_trans (norm_add_le _ _) ?_
    rw [hw1]
    gcongr
    refine le_trans (norm_sub_le _ _) ?_
    gcongr
    · refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, hw1, hw1, mul_one, mul_one]
    · refine le_trans (norm_sum_le _ _) (sum_le_sum fun k _ => ?_)
      rw [norm_mul, hw1, mul_one]
  have hfin : (1 / 2 + 1 / (4 * δ)) + (1 / 2 + 1 / (4 * δ)) + (1 / (2 * δ) + 1 / (2 * δ)) / 2 + 1
      ≤ 2 / δ := by
    have e1 : (1 / 2 + 1 / (4 * δ)) + (1 / 2 + 1 / (4 * δ)) + (1 / (2 * δ) + 1 / (2 * δ)) / 2 + 1
        = 2 + 1 / δ := by field_simp; ring
    rw [e1]
    have : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have e2 : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith
  linarith

/-- **Discrete Kusmin–Landau.** If `u(n) = g(n+1) − g(n)` is monotone on `[A, B)` and
`k + δ ≤ u(n) ≤ k + 1 − δ` there (`k ∈ ℤ`, `0 < δ ≤ 1/2`), then `‖∑_{n=A}^{B} e(g n)‖ ≤ 2/δ`. -/
theorem kusmin_landau (g : ℤ → ℝ) (A B k : ℤ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hu : ∀ n, A ≤ n → n < B → k + δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ k + 1 - δ)
    (hmono : (∀ n, A ≤ n → n + 1 < B → g (n + 1) - g n ≤ g (n + 2) - g (n + 1)) ∨
      (∀ n, A ≤ n → n + 1 < B → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n)) :
    ‖∑ n ∈ Icc A B, e (g n)‖ ≤ 2 / δ := by
  rcases lt_or_ge B A with hBA | hAB
  · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]; positivity
  set N := (B - A).toNat
  set φ : ℕ → ℝ := fun j => g (A + j) - k * (j : ℝ)
  have hsum : ∑ n ∈ Icc A B, e (g n) = ∑ j ∈ range (N + 1), e (φ j) := by
    rw [Icc_eq_image, sum_image (fun a _ b _ h => by simpa using h),
      show (B + 1 - A).toNat = N + 1 by omega]
    refine sum_congr rfl fun j _ => ?_
    simp only [φ]
    rw [sub_eq_add_neg, e_add, show -((k : ℝ) * (j : ℝ)) = ((-(k * j) : ℤ) : ℝ) by push_cast; ring,
      (e_eq_one_iff _).mpr ⟨_, rfl⟩, mul_one]
  have hφ : ∀ j : ℕ, φ (j + 1) - φ j = g (A + j + 1) - g (A + j) - k := by
    intro j; simp only [φ]; push_cast; ring_nf
  have hφ2 : ∀ j : ℕ, φ (j + 2) - φ (j + 1) = g (A + j + 1 + 1) - g (A + j + 1) - k := by
    intro j; simp only [φ]; push_cast; ring_nf
  rw [hsum]
  apply kl_nat φ N δ hδ hδ2
  · intro j hj
    have := hu (A + j) (by omega) (by omega)
    rw [hφ]; constructor <;> linarith [this.1, this.2]
  · rcases hmono with hm | hm
    · left; intro j hj
      have := hm (A + j) (by omega) (by omega)
      rw [hφ2, hφ j]; rw [show A + (j : ℤ) + 2 = A + j + 1 + 1 by ring] at this; linarith
    · right; intro j hj
      have := hm (A + j) (by omega) (by omega)
      rw [hφ2, hφ j]; rw [show A + (j : ℤ) + 2 = A + j + 1 + 1 by ring] at this; linarith

end Weyl

#print axioms Weyl.kusmin_landau
