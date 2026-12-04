import Proofs.TailBound

/-!
# Twisted Weyl sums and twisted complete sums

Weyl's inequality for the phase `α·P(x) + γ·x`: the linear twist cancels in the second difference,
so the bound of `weyl_inequality` holds verbatim. Consequently the twisted complete sums

  Ŝ(q, a, b) = (1/(6q)) · ∑_{r < 6q} e(a·Q(r)/q + b·r/(6q))

satisfy the same bound `‖Ŝ(q, a, b)‖⁴ ≤ C_s·q^{1/10}/q` as `S(q, a) = Ŝ(q, a, 0)`.
-/

namespace Weyl

open Complex Finset

/-- The twisted Weyl sum `∑_{x=1}^{X} e(α·P(x) + γ·x)`. -/
noncomputable def ftw (α γ : ℝ) (X : ℕ) : ℂ := ∑ x ∈ Icc (1 : ℤ) X, e (α * P x + γ * x)

lemma second_diff_tw (α γ : ℝ) (h k y : ℤ) :
    ((α * P (y + k + h) + γ * ((y + k + h : ℤ) : ℝ)) - (α * P (y + k) + γ * ((y + k : ℤ) : ℝ))) -
      ((α * P (y + h) + γ * ((y + h : ℤ) : ℝ)) - (α * P y + γ * (y : ℝ))) =
      (α * h * k) * y + α * h * k * (h + k) / 2 := by
  unfold P; push_cast; ring

/-- **Twisted Weyl differencing.** `‖∑ e(αP(x) + γx)‖⁴ ≤ (2X+1)·∑_{|h|,|k| ≤ X} F(X, α·h·k)`. -/
theorem weyl_diff_tw (α γ : ℝ) (X : ℕ) :
    ‖ftw α γ X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X,
      F X (α * h * k) := by
  set φ : ℤ → ℝ := fun x => α * P x + γ * x
  have h1 := differencing φ 1 X X (by omega)
  set T : ℤ → ℝ := fun h => ‖∑ y ∈ Icc (max 1 (1 - h)) (min (X : ℤ) (X - h)),
    e (φ (y + h) - φ y)‖
  have h2 : ∀ h ∈ Icc (-(X : ℤ)) X, T h ^ 2 ≤ ∑ k ∈ Icc (-(X : ℤ)) X, F X (α * h * k) := by
    intro h _
    set A := max 1 (1 - h)
    set B := min (X : ℤ) (X - h)
    have hd := differencing (fun y => φ (y + h) - φ y) A B X (by omega)
    refine le_trans hd (sum_le_sum fun k _ => ?_)
    have hc := card_Icc_le (max A (A - k)) (min B (B - k)) X (by omega) (by omega)
    have := lin_bound_F (α * h * k) (α * h * k * (h + k) / 2) (max A (A - k)) (min B (B - k))
      X hc
    have heq : ∑ y ∈ Icc (max A (A - k)) (min B (B - k)),
        e (φ (y + k + h) - φ (y + k) - (φ (y + h) - φ y)) =
        ∑ y ∈ Icc (max A (A - k)) (min B (B - k)),
        e (α * h * k * y + α * h * k * (h + k) / 2) :=
      sum_congr rfl fun y _ => by
        congr 1; simp only [φ]; linarith [second_diff_tw α γ h k y]
    rw [heq]; exact this
  have hcard : ((Icc (-(X : ℤ)) X).card : ℝ) = 2 * X + 1 := by
    rw [Int.card_Icc]
    have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
    rw [this]; push_cast; ring
  have hCS := sq_sum_le_card_mul_sum_sq (s := Icc (-(X : ℤ)) X) (f := T)
  calc ‖ftw α γ X‖ ^ 4 = (‖ftw α γ X‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ h ∈ Icc (-(X : ℤ)) X, T h) ^ 2 := by
        gcongr
        exact h1
    _ ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, T h ^ 2 := by rw [← hcard]; exact hCS
    _ ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X, F X (α * h * k) := by
        gcongr with h hh
        exact h2 h hh

/-- **Twisted Weyl inequality.** Same bound as `weyl_inequality`, for any twist `γ`. -/
theorem weyl_inequality_tw (α γ : ℝ) (X q : ℕ) (a : ℤ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ‖ftw α γ X‖ ^ 4 ≤ (2 * X + 1) * ((4 * X + 2) * X +
      4 * D * (((X : ℝ) ^ 2 / q + 1) * (6 * X + q * (1 + Real.log q)))) := by
  have h1 := weyl_diff_tw α γ X
  have h2 := double_sum_le α X D hD
  have h3 := min_sum α a q hq hcop hα X (Nat.cast_nonneg X) (X ^ 2)
  push_cast at h3
  have hX : (0 : ℝ) ≤ 2 * X + 1 := by positivity
  calc ‖ftw α γ X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X,
        F X (α * h * k) := h1
    _ ≤ (2 * X + 1) * ((4 * X + 2) * X +
        4 * D * ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hX
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hX
        have : (0 : ℝ) ≤ 4 * D := by positivity
        have h3' : ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ)) ≤
            ((X : ℝ) ^ 2 / q + 1) * (6 * X + q * (1 + Real.log q)) := by
          convert h3 using 3; push_cast; ring_nf
        nlinarith [mul_le_mul_of_nonneg_left h3' this]

/-! ### Twisted complete sums -/

/-- The twisted complete sum `Ŝ(q, a, b) = (1/(6q))·∑_{r<6q} e(a·Q(r)/q + b·r/(6q))`. -/
noncomputable def Stw (q : ℕ) (a b : ℤ) : ℂ :=
  (1 / (6 * q : ℂ)) * ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ) + (b : ℝ) * r / (6 * q))

lemma Stw_zero (q : ℕ) (a : ℤ) : Stw q a 0 = Scomp q a := by
  unfold Stw Scomp; simp

/-- Summing a sequence with `T M = T 0` over `[0, M)` or over `[1, M]` gives the same. -/
lemma sum_range_eq_Icc (T : ℤ → ℂ) (M : ℕ) (hM : 0 < M) (hT : T M = T 0) :
    ∑ r ∈ range M, T r = ∑ x ∈ Icc (1 : ℤ) M, T x := by
  rw [Icc_eq_image, sum_image (fun a _ b _ h => by simpa using h),
    show ((M : ℤ) + 1 - 1).toNat = M by omega]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ]
  push_cast at hT ⊢
  rw [show (1 : ℤ) + (m : ℤ) = (m : ℤ) + 1 by ring, hT]
  congr 1
  exact sum_congr rfl fun k _ => by ring_nf

/-- One period of the twisted phases is a twisted Weyl sum over `[1, 6q]`. -/
lemma period_sum_tw (q : ℕ) (hq : 0 < q) (a b : ℤ) :
    ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ) + (b : ℝ) * r / (6 * q)) =
      ftw ((a : ℝ) / q) ((b : ℝ) / (6 * q)) (6 * q) := by
  set T : ℤ → ℂ := fun x => e ((a : ℝ) / q * (Q x : ℝ) + (b : ℝ) * x / (6 * q))
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hT : T ((6 * q : ℕ) : ℤ) = T 0 := by
    simp only [T]
    rw [e_add, e_add, e_period q hq a ((6 * q : ℕ) : ℤ)]
    have h1 : ((6 * q : ℕ) : ℤ) % (6 * (q : ℤ)) = 0 := by push_cast; exact Int.emod_self
    have h2 : (b : ℝ) * (((6 * q : ℕ) : ℤ) : ℝ) / (6 * q) = ((b : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [h1, h2, (e_eq_one_iff _).mpr ⟨b, rfl⟩]
    have he0 : e 0 = 1 := (e_eq_one_iff 0).mpr ⟨0, by simp⟩
    simp [he0]
  calc ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ) + (b : ℝ) * r / (6 * q))
      = ∑ r ∈ range (6 * q), T r := sum_congr rfl fun r _ => by simp only [T, Int.cast_natCast]
    _ = ∑ x ∈ Icc (1 : ℤ) ((6 * q : ℕ) : ℤ), T x := sum_range_eq_Icc T (6 * q) (by omega) hT
    _ = _ := by
        rw [ftw]
        refine sum_congr rfl fun x _ => ?_
        simp only [T]
        rw [P_eq_Q]; congr 1; ring

/-- **Twisted complete sums, Weyl form.** -/
theorem Stw_bound (q : ℕ) (hq : 0 < q) (a b : ℤ) (hcop : IsCoprime a (q : ℤ)) (D : ℝ)
    (hD0 : 0 ≤ D) (hD : ∀ n ∈ range ((6 * q) ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ‖Stw q a b‖ ^ 4 ≤ (2 * (6 * q : ℕ) + 1) * ((4 * (6 * q : ℕ) + 2) * (6 * q : ℕ) +
      4 * D * ((((6 * q : ℕ) : ℝ) ^ 2 / q + 1) * (6 * (6 * q : ℕ) + q * (1 + Real.log q)))) /
        ((6 * q : ℕ) : ℝ) ^ 4 := by
  have hw := weyl_inequality_tw ((a : ℝ) / q) ((b : ℝ) / (6 * q)) (6 * q) q a hq hcop (by simp)
    D hD0 hD
  rw [← period_sum_tw q hq a b] at hw
  have hM : (0 : ℝ) < ((6 * q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 6 * q by omega)
  have hS : (Stw q a b) = (1 / (((6 * q : ℕ) : ℝ) : ℂ)) *
      ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ) + (b : ℝ) * r / (6 * q)) := by
    rw [Stw]; congr 1; push_cast; ring
  rw [hS, norm_mul, mul_pow, le_div_iff₀ (by positivity)]
  have hn : ‖(1 / (((6 * q : ℕ) : ℝ) : ℂ))‖ = 1 / ((6 * q : ℕ) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  rw [hn]
  generalize ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ) + (b : ℝ) * r / (6 * q)) = S at hw ⊢
  have : (1 / ((6 * q : ℕ) : ℝ)) ^ 4 * ‖S‖ ^ 4 * ((6 * q : ℕ) : ℝ) ^ 4 = ‖S‖ ^ 4 := by
    field_simp
  rw [this]
  exact hw

/-- **Power bound for twisted complete sums.** `‖Ŝ(q, a, b)‖⁴ ≤ C_s·q^{1/10}/q` for every `b`. -/
theorem S4tw_bound (q : ℕ) (hq : 0 < q) (a b : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    ‖Stw q a b‖ ^ 4 ≤ Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q) := by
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
  have hS := Stw_bound q hq a b hcop D hD0 hD
  refine le_trans hS ?_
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
    have hDl : 0 ≤ D * (37 + Real.log q) := by positivity
    have h4 : 4 * D * ((36 * q + 1) * (q * (37 + Real.log q))) ≤
        148 * q ^ 2 * (D * (37 + Real.log q)) := by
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
    _ ≤ 13 * (q : ℝ) ^ 3 * (156 * (q : ℝ) ^ ((1 : ℝ) / 10) +
          148 * (57 * c1 * (q : ℝ) ^ ((1 : ℝ) / 10))) := by
        gcongr
        nlinarith
    _ = Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q) * (1296 * (q : ℝ) ^ 4) := by
        simp only [Cs, c1]; field_simp; ring

/-- `‖Ŝ(q, a, b)‖ ≤ (C_s·q^{1/10}/q)^{1/4}`. -/
theorem Stw_norm_le (q : ℕ) (hq : 0 < q) (a b : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    ‖Stw q a b‖ ≤ (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ ((1 : ℝ) / 4) := by
  have h4 := S4tw_bound q hq a b hcop
  have e4 : (‖Stw q a b‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖Stw q a b‖ := by
    rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by norm_num)
  rw [← e4]
  exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)

end Weyl

#print axioms Weyl.weyl_inequality_tw
#print axioms Weyl.S4tw_bound
#print axioms Weyl.Stw_norm_le
