import Proofs.FourBounds

/-!
# Almost-all-4: the minor arcs

If the Dirichlet approximation `a/q` of `α` (with `q ≤ 2P²`) is not on a major arc
(`q ≤ Λ` and `|α − a/q| ≤ Λ/(2qP³)`), then for `X ≤ P` the β-aware Weyl inequality gives
`‖f(α; X)‖⁴ ≤ B := (2P+1)((4P+2)P + 4D(6P²(1 + log 2P²) + (1 + log P²)·2P³/Λ))`,
hence `‖f_A(α)‖² ≤ 4√B` for `A = [a₁, P]`.
-/

namespace Weyl

open Finset

/-- The minor-arc bound for `‖f‖⁴`. -/
noncomputable def BminA (P Λ : ℕ) (D : ℝ) : ℝ :=
  (2 * P + 1) * ((4 * P + 2) * P + 4 * D * (6 * (P : ℝ) ^ 2 * (1 + Real.log (2 * (P : ℝ) ^ 2)) +
    (1 + Real.log ((P : ℝ) ^ 2)) * (2 * (P : ℝ) ^ 3 / Λ)))

lemma f_minor (X P Λ : ℕ) (hX : 1 ≤ X) (hXP : X ≤ P) (hΛ : 1 ≤ Λ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) (α : ℝ) (q : ℕ) (a : ℤ)
    (hq0 : 0 < q) (hqK : q ≤ 2 * P ^ 2) (hcop : IsCoprime a (q : ℤ))
    (hβK : |α - a / q| ≤ 1 / (q * (((2 * P ^ 2 : ℕ) : ℝ) + 1)))
    (hmin : ¬ (q ≤ Λ ∧ |α - a / q| ≤ Λ / (2 * q * (P : ℝ) ^ 3))) :
    ‖f α X‖ ^ 4 ≤ BminA P Λ D := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXPr : (X : ℝ) ≤ P := by exact_mod_cast hXP
  have hPr : (1 : ℝ) ≤ P := le_trans hXr hXPr
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqK' : (q : ℝ) ≤ 2 * (P : ℝ) ^ 2 := by exact_mod_cast hqK
  have hΛr : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  set β := |α - a / q|
  have hβ0 : 0 ≤ β := abs_nonneg _
  have hβ : |α - a / q| ≤ 1 / (2 * q * ((X ^ 2 : ℕ) : ℝ)) := by
    refine le_trans hβK (one_div_le_one_div_of_le (by positivity) ?_)
    have hX2 : (X : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hXPr 2
    push_cast; nlinarith [mul_le_mul_of_nonneg_left hX2 hqr.le]
  have hw := weyl_beta α X q a hX hq0 hcop hβ D hD0 hD
  -- the minor condition: q·(1 + 2X³β) ≥ Λ·X³/P³
  have hZ : (2 * X * (X ^ 2 : ℕ) : ℝ) / (q * (1 + 2 * X * (X ^ 2 : ℕ) * β)) ≤ 2 * (P : ℝ) ^ 3 / Λ := by
    push_cast
    have hX3 : (0 : ℝ) < X ^ 3 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    by_cases hqΛ : q ≤ Λ
    · have hb : Λ / (2 * q * (P : ℝ) ^ 3) < β := by
        by_contra h; push Not at h; exact hmin ⟨hqΛ, h⟩
      rw [div_lt_iff₀ (by positivity)] at hb
      have hP3 : (X : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hXPr 3
      nlinarith [mul_le_mul_of_nonneg_left hP3 (by positivity : (0 : ℝ) ≤ 2 * X * X ^ 2 * Λ),
        mul_pos hqr hX3]
    · push Not at hqΛ
      have : (Λ : ℝ) < q := by exact_mod_cast hqΛ
      have hP3 : (X : ℝ) ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hXPr 3
      have h1 : (X : ℝ) ^ 3 * Λ ≤ (P : ℝ) ^ 3 * q :=
        mul_le_mul hP3 this.le (by positivity) (by positivity)
      have h2 : 0 ≤ (P : ℝ) ^ 3 * q * (X * X ^ 2 * β) := by positivity
      have e1 : 2 * (P : ℝ) ^ 3 * (q * (1 + 2 * X * X ^ 2 * β)) =
          2 * ((P : ℝ) ^ 3 * q) + 4 * ((P : ℝ) ^ 3 * q * (X * X ^ 2 * β)) := by ring
      have e2 : 2 * (X : ℝ) * X ^ 2 * Λ = 2 * ((X : ℝ) ^ 3 * Λ) := by ring
      rw [e1, e2]; linarith
  have hlogq : Real.log q ≤ Real.log (2 * (P : ℝ) ^ 2) := Real.log_le_log hqr hqK'
  have hlogX : Real.log ((X ^ 2 : ℕ) : ℝ) ≤ Real.log ((P : ℝ) ^ 2) := by
    push_cast; exact Real.log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) hXPr 2)
  have hlogX0 : 0 ≤ 1 + Real.log ((X ^ 2 : ℕ) : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((X ^ 2 : ℕ) : ℝ) by push_cast; nlinarith); linarith
  have hlogq0 : 0 ≤ 1 + Real.log q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq0); linarith
  have hX2 : ((X ^ 2 : ℕ) : ℝ) + q ≤ 3 * (P : ℝ) ^ 2 := by push_cast; nlinarith
  have hT1 : 2 * (((X ^ 2 : ℕ) : ℝ) + q) * (1 + Real.log q) ≤
      6 * (P : ℝ) ^ 2 * (1 + Real.log (2 * (P : ℝ) ^ 2)) := by
    have := mul_le_mul hX2 (show 1 + Real.log q ≤ 1 + Real.log (2 * (P : ℝ) ^ 2) by linarith)
      hlogq0 (by positivity)
    linarith
  have hT2 : (1 + Real.log ((X ^ 2 : ℕ) : ℝ)) * (2 * X * (X ^ 2 : ℕ) /
      (q * (1 + 2 * X * (X ^ 2 : ℕ) * |α - a / q|))) ≤
      (1 + Real.log ((P : ℝ) ^ 2)) * (2 * (P : ℝ) ^ 3 / Λ) := by
    have hZ0 : 0 ≤ (2 * X * (X ^ 2 : ℕ) : ℝ) / (q * (1 + 2 * X * (X ^ 2 : ℕ) * β)) := by positivity
    exact mul_le_mul (by linarith) hZ hZ0 (by linarith)
  have hinner : (4 * X + 2) * X + 4 * D * (2 * (((X ^ 2 : ℕ) : ℝ) + q) * (1 + Real.log q) +
      (1 + Real.log ((X ^ 2 : ℕ) : ℝ)) * (2 * X * (X ^ 2 : ℕ) /
        (q * (1 + 2 * X * (X ^ 2 : ℕ) * |α - a / q|)))) ≤
      (4 * P + 2) * P + 4 * D * (6 * (P : ℝ) ^ 2 * (1 + Real.log (2 * (P : ℝ) ^ 2)) +
        (1 + Real.log ((P : ℝ) ^ 2)) * (2 * (P : ℝ) ^ 3 / Λ)) := by
    have h1 : (4 * (X : ℝ) + 2) * X ≤ (4 * P + 2) * P := by nlinarith
    have h4D : 0 ≤ 4 * D := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) h4D]
  unfold BminA
  refine le_trans hw ?_
  apply mul_le_mul (by linarith) hinner _ (by positivity)
  have : 0 ≤ (4 * (X : ℝ) + 2) * X := by positivity
  have h2 : 0 ≤ 4 * D * (2 * (((X ^ 2 : ℕ) : ℝ) + q) * (1 + Real.log q) +
      (1 + Real.log ((X ^ 2 : ℕ) : ℝ)) * (2 * X * (X ^ 2 : ℕ) /
        (q * (1 + 2 * X * (X ^ 2 : ℕ) * |α - a / q|)))) := by positivity
  linarith

/-- `f_A = f(a₂) − f(a₁ − 1)`. -/
lemma fA_eq_sub (a₁ a₂ : ℕ) (h1 : 1 ≤ a₁) (h12 : a₁ ≤ a₂) (α : ℝ) :
    fA a₁ a₂ α = f α a₂ - f α (a₁ - 1) := by
  rw [f_eq_fQ, f_eq_fQ, fA, fQ, fQ, eq_sub_iff_add_eq]
  have hd : Disjoint (Icc (a₁ : ℤ) a₂) (Icc (1 : ℤ) ((a₁ - 1 : ℕ) : ℤ)) := by
    rw [disjoint_left]; intro x hx hy; simp only [mem_Icc] at hx hy; push_cast at hy; omega
  rw [← sum_union hd]
  congr 1
  ext x; simp only [mem_union, mem_Icc]; push_cast; omega

/-- **Minor arcs for `f_A`.** -/
theorem fA_minor (a₁ a₂ Λ : ℕ) (h2 : 2 ≤ a₁) (h12 : a₁ ≤ a₂) (hΛ : 1 ≤ Λ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (a₂ ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) (α : ℝ) (q : ℕ) (a : ℤ)
    (hq0 : 0 < q) (hqK : q ≤ 2 * a₂ ^ 2) (hcop : IsCoprime a (q : ℤ))
    (hβK : |α - a / q| ≤ 1 / (q * (((2 * a₂ ^ 2 : ℕ) : ℝ) + 1)))
    (hmin : ¬ (q ≤ Λ ∧ |α - a / q| ≤ Λ / (2 * q * (a₂ : ℝ) ^ 3))) :
    ‖fA a₁ a₂ α‖ ^ 2 ≤ 4 * Real.sqrt (BminA a₂ Λ D) := by
  have hX1 := f_minor a₂ a₂ Λ (by omega) le_rfl hΛ D hD0 hD α q a hq0 hqK hcop hβK hmin
  have hD2 : ∀ n ∈ range ((a₁ - 1) ^ 2), ((n + 1).divisors.card : ℝ) ≤ D := by
    intro n hn
    apply hD n
    simp only [mem_range] at hn ⊢
    exact lt_of_lt_of_le hn (Nat.pow_le_pow_left (by omega) 2)
  have hX2 := f_minor (a₁ - 1) a₂ Λ (by omega) (by omega) hΛ D hD0 hD2 α q a hq0 hqK hcop hβK hmin
  have hB0 : 0 ≤ BminA a₂ Λ D := le_trans (by positivity) hX1
  have hs : ∀ X : ℕ, ‖f α X‖ ^ 4 ≤ BminA a₂ Λ D → ‖f α X‖ ≤ Real.sqrt (Real.sqrt (BminA a₂ Λ D)) := by
    intro X h
    rw [Real.le_sqrt (norm_nonneg _) (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) hB0]
    calc (‖f α X‖ ^ 2) ^ 2 = ‖f α X‖ ^ 4 := by ring
      _ ≤ _ := h
  have h1 := hs _ hX1
  have h2' := hs _ hX2
  rw [fA_eq_sub a₁ a₂ (by omega) h12]
  have hsq : Real.sqrt (Real.sqrt (BminA a₂ Λ D)) ^ 2 = Real.sqrt (BminA a₂ Λ D) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  calc ‖f α a₂ - f α (a₁ - 1)‖ ^ 2 ≤ (‖f α a₂‖ + ‖f α (a₁ - 1)‖) ^ 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 * Real.sqrt (Real.sqrt (BminA a₂ Λ D))) ^ 2 := by gcongr; linarith
    _ = 4 * Real.sqrt (BminA a₂ Λ D) := by rw [mul_pow, hsq]; ring

end Weyl

#print axioms Weyl.fA_minor
