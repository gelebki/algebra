import Proofs.FourMajorant
import Proofs.Approx
import Proofs.Decomp

/-!
# Almost-all-4: the error term, pointwise

`F(α) = f_A(α)²·f_B(α)²` with `f_A` over `[a₁, a₂]` and `f_B` over `[1, R]`. With Fejér weights
`wt` on the core arcs (`q ≤ Λ₀`, offsets `|m| < L`):

  E(n) = ∑_j (1 − wt(j))·F(j/N)/N·e(−jn/N),  ∑_n |E(n)|² = (1/N)·∑_j (1 − wt(j))²·|F(j/N)|².

Each frequency is bounded pointwise either by a minor-arc bound times `|f_A|²|f_B|⁴` (summed by
Theorem A) or by the general majorant `V(j)·|f_B|⁴` (summed by `sum_Vgen_le`).
-/

namespace Weyl

open Complex Finset

lemma fA_eq_GQ (a₁ a₂ : ℤ) (α : ℝ) : fA a₁ a₂ α = GQ α a₁ a₂ := rfl

/-- `F(α) = f_A(α)²·f_B(α)²`. -/
noncomputable def Fmix (a₁ a₂ : ℤ) (R : ℕ) (α : ℝ) : ℂ := fA a₁ a₂ α ^ 2 * fQ α R ^ 2

/-- The error term. -/
noncomputable def Ew4 (a₁ a₂ : ℤ) (R N Λ₀ L n : ℕ) : ℂ :=
  ∑ j ∈ range N, ((1 - wt N Λ₀ L j : ℝ) * Fmix a₁ a₂ R ((j : ℝ) / N) / N) * e (-((j : ℝ) / N * n))

lemma Ew4_parseval (a₁ a₂ : ℤ) (R N Λ₀ L : ℕ) (hN : 0 < N) :
    ∑ n ∈ range N, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ j ∈ range N, (1 - wt N Λ₀ L j) ^ 2 *
        (‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 4 * ‖fQ ((j : ℝ) / N) R‖ ^ 4) := by
  unfold Ew4
  rw [parseval N hN (range N) subset_rfl, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, Fmix, norm_mul,
    norm_pow, norm_pow, div_pow, mul_pow, sq_abs]
  field_simp

lemma pow4_add_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (u + v), mul_nonneg hu hv, sq_nonneg (u ^ 2 - v ^ 2),
    mul_nonneg (mul_nonneg hu hv) (sq_nonneg (u - v))]

/-- The weight `φ(q, m)`: `(m/L)²` on the core, `1` elsewhere. -/
noncomputable def phiW (Λ₀ L q : ℕ) (m : ℤ) : ℝ :=
  if q ≤ Λ₀ ∧ |m| < L then ((m : ℝ) / L) ^ 2 else 1

lemma phiW_nonneg (Λ₀ L q : ℕ) (m : ℤ) : 0 ≤ phiW Λ₀ L q m := by
  unfold phiW; split_ifs <;> positivity

/-- The arc weight `W(q, m) = 8E⁴ + 8·s(q)·φ(q, m)·g_A(m)`. -/
noncomputable def W4 (E : ℝ) (s : ℕ → ℝ) (gA : ℤ → ℝ) (Λ₀ L q : ℕ) (m : ℤ) : ℝ :=
  8 * E ^ 4 + 8 * s q * phiW Λ₀ L q m * gA m

set_option maxHeartbeats 1000000 in
/-- **Pointwise bound for the error integrand.** -/
theorem err_pointwise (a₁ a₂ : ℤ) (R N Λ Λ₀ L K : ℕ) (hN0 : 0 < N)
    (hdivΛ : ∀ q, 1 ≤ q → q ≤ Λ → q ∣ N) (hΛ₀Λ : Λ₀ ≤ Λ) (hsep : 2 * L * Λ₀ ^ 2 < N) (hK : 0 < K)
    (δ : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (happrox : ∀ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q → q ≤ Λ → IsCoprime a (q : ℤ) → |β| ≤ δ q →
      ‖fA a₁ a₂ ((a : ℝ) / q + β) - Scomp q a * fA a₁ a₂ β‖ ≤ E)
    (s : ℕ → ℝ) (hs0 : ∀ q, 0 ≤ s q)
    (hs : ∀ (q : ℕ) (a : ℤ), 0 < q → IsCoprime a (q : ℤ) → ‖Scomp q a‖ ^ 4 ≤ s q)
    (gA : ℤ → ℝ) (hg : ∀ m : ℤ, ‖fA a₁ a₂ ((m : ℝ) / N)‖ ^ 4 ≤ gA m)
    (Umin : ℝ) (hU0 : 0 ≤ Umin) (hminor : ∀ (α : ℝ) (q : ℕ) (a : ℤ), 0 < q → q ≤ K → IsCoprime a (q : ℤ) →
      |α - a / q| ≤ 1 / (q * ((K : ℝ) + 1)) → ¬ (q ≤ Λ ∧ |α - a / q| ≤ δ q) →
      ‖fA a₁ a₂ α‖ ^ 2 ≤ Umin)
    (j : ℕ) (hj : j < N) :
    (1 - wt N Λ₀ L j) ^ 2 * (‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 4 * ‖fQ ((j : ℝ) / N) R‖ ^ 4) ≤
      Umin * (‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4) +
      Vgen N Λ (fun q => ⌊(N : ℝ) * δ q⌋₊) (W4 E s gA Λ₀ L) j * ‖fQ ((j : ℝ) / N) R‖ ^ 4 := by
  set α : ℝ := (j : ℝ) / N
  set B4 := ‖fQ α R‖ ^ 4
  set A := ‖fA a₁ a₂ α‖
  have hB0 : 0 ≤ B4 := by positivity
  have hA0 : 0 ≤ A := norm_nonneg _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hw1 : wt N Λ₀ L j ≤ 1 := wt_le_one N Λ₀ L hN0
    (fun q h1 h2 => hdivΛ q h1 (le_trans h2 hΛ₀Λ)) hsep j
  have hw0 : 0 ≤ wt N Λ₀ L j := wt_nonneg N Λ₀ L j
  have h1w : (1 - wt N Λ₀ L j) ^ 2 ≤ 1 := by nlinarith
  have hVnn : 0 ≤ Vgen N Λ (fun q => ⌊(N : ℝ) * δ q⌋₊) (W4 E s gA Λ₀ L) j * B4 := by
    apply mul_nonneg _ hB0
    unfold Vgen
    refine sum_nonneg fun q _ => sum_nonneg fun a _ => sum_nonneg fun m _ => ?_
    split_ifs
    · unfold W4
      have := hs0 q; have := phiW_nonneg Λ₀ L q m
      have hgm : 0 ≤ gA m := le_trans (by positivity) (hg m)
      positivity
    · exact le_refl _
  obtain ⟨a', q, hq0, hqK, hcop, hβK⟩ := dirichlet_coprime α K hK
  by_cases hmaj : q ≤ Λ ∧ |α - a' / q| ≤ δ q
  · -- major arc
    obtain ⟨hqΛ, hδ⟩ := hmaj
    obtain ⟨n, hn⟩ := hdivΛ q hq0 hqΛ
    have hnq : N / q = n := by rw [hn]; exact Nat.mul_div_cancel_left n hq0
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn; omega
      · exact h
    set m : ℤ := j - a' * n
    have hβm : α - a' / q = (m : ℝ) / N := by
      simp only [α, m]; rw [hn]; push_cast
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
      field_simp
    have hαsplit : α = (a' : ℝ) / q + (m : ℝ) / N := by linarith
    -- the residue a and membership in the majorant
    set a : ℕ := (a' % q).toNat
    have ha : (a : ℤ) = a' % q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq0.ne'))
    have haq : a ∈ range q := by
      simp only [mem_range]
      have : a' % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
      omega
    have hcong : (j : ℤ) ≡ (a : ℤ) * (N / q : ℕ) + m [ZMOD N] := by
      rw [hnq, ha]
      have hdec := Int.emod_add_mul_ediv a' q
      apply (Int.modEq_iff_dvd).mpr
      refine ⟨-(a' / q), ?_⟩
      simp only [m]; rw [hn]; push_cast
      linear_combination (n : ℤ) * hdec
    have hmL : m ∈ Icc (-((⌊(N : ℝ) * δ q⌋₊ : ℕ) : ℤ)) (⌊(N : ℝ) * δ q⌋₊) := by
      have h1 : |(m : ℝ)| ≤ N * δ q := by
        rw [hβm, abs_div, abs_of_pos hNr, div_le_iff₀ hNr] at hδ; linarith
      have h2 : (m.natAbs : ℝ) ≤ N * δ q := by rw [Nat.cast_natAbs, Int.cast_abs]; exact h1
      have h3 : m.natAbs ≤ ⌊(N : ℝ) * δ q⌋₊ := Nat.le_floor h2
      simp only [mem_Icc]; omega
    have hV := Vgen_ge N Λ (fun q => ⌊(N : ℝ) * δ q⌋₊) (W4 E s gA Λ₀ L) (by
      intro q m; unfold W4
      have := hs0 q; have := phiW_nonneg Λ₀ L q m
      have hgm : 0 ≤ gA m := le_trans (by positivity) (hg m)
      positivity) j q a m (by simp only [mem_Icc]; omega) haq hmL hcong
    -- approximation
    have hap := happrox q a' ((m : ℝ) / N) hq0 hqΛ hcop (by rw [← hβm]; exact hδ)
    rw [← hαsplit] at hap
    set u := ‖Scomp q a'‖ * ‖fA a₁ a₂ ((m : ℝ) / N)‖
    have hu0 : 0 ≤ u := by positivity
    have hAu : A ≤ u + E := by
      calc A = ‖(fA a₁ a₂ α - Scomp q a' * fA a₁ a₂ ((m : ℝ) / N)) +
            Scomp q a' * fA a₁ a₂ ((m : ℝ) / N)‖ := by rw [sub_add_cancel]
        _ ≤ E + u := by
            refine le_trans (norm_add_le _ _) (add_le_add hap ?_); rw [norm_mul]
        _ = u + E := add_comm _ _
    have hA4 : A ^ 4 ≤ 8 * (u ^ 4 + E ^ 4) :=
      le_trans (pow_le_pow_left₀ hA0 hAu 4) (pow4_add_le u E hu0 hE)
    have hu4 : u ^ 4 ≤ s q * gA m := by
      simp only [u]; rw [mul_pow]
      exact mul_le_mul (hs q a' hq0 hcop) (hg m) (by positivity) (hs0 q)
    -- the Fejér factor
    have hphi : (1 - wt N Λ₀ L j) ^ 2 ≤ phiW Λ₀ L q m := by
      unfold phiW
      split_ifs with hc
      · obtain ⟨hqc, hmc⟩ := hc
        have hfr : (q, a) ∈ Fr Λ₀ := by
          simp only [Fr, mem_filter, mem_Icc, mem_product, mem_range]
          refine ⟨⟨⟨hq0, hqc⟩, by have := mem_range.mp haq; omega⟩, mem_range.mp haq, ?_⟩
          have : IsCoprime (a' % q) (q : ℤ) := by
            have := hcop.add_mul_left_left (-(a' / q))
            rwa [show a' + (q : ℤ) * -(a' / q) = a' % q by
              have := Int.emod_add_mul_ediv a' q; linarith] at this
          rw [← ha] at this
          exact Nat.isCoprime_iff_coprime.mp this
        have hx : ((q, a), m) ∈ Ix Λ₀ L := by
          simp only [Ix, mem_product, mem_Ioo]
          exact ⟨hfr, (abs_lt.mp hmc).1, (abs_lt.mp hmc).2⟩
        have hι : ι N q a m = j := by
          have h1 := ι_cast N q a m hN0
          have h2 : ((j : ℤ)) % N = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
          have h3 : (j : ℤ) % N = (((a * (N / q) : ℕ) : ℤ) + m) % N := by
            have := hcong; push_cast at this ⊢; exact this
          omega
        have hwt := wt_on N Λ₀ L hN0 (fun q h1 h2 => hdivΛ q h1 (le_trans h2 hΛ₀Λ)) hsep ((q, a), m) hx
        simp only at hwt
        rw [hι] at hwt
        have hmabs : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
        have hL : 0 < L := by have := abs_nonneg m; omega
        have hLr : (0 : ℝ) < L := by exact_mod_cast hL
        have hc := cnt_ge L m hmc
        have hcr : ((L : ℝ) - m.natAbs) ≤ cnt L m := by
          have : (L - m.natAbs : ℕ) ≤ cnt L m := hc
          have hle : m.natAbs ≤ L := by omega
          calc ((L : ℝ) - m.natAbs) = ((L - m.natAbs : ℕ) : ℝ) := by rw [Nat.cast_sub hle]
            _ ≤ cnt L m := by exact_mod_cast this
        have h1w' : 1 - wt N Λ₀ L j ≤ |(m : ℝ)| / L := by
          rw [hwt]
          have e1 : (1 : ℝ) - (cnt L m : ℝ) / L = ((L : ℝ) - cnt L m) / L := by field_simp
          rw [e1]
          apply div_le_div_of_nonneg_right _ hLr.le
          have : |(m : ℝ)| = m.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
          rw [this]; linarith
        have h0w : 0 ≤ 1 - wt N Λ₀ L j := by linarith
        calc (1 - wt N Λ₀ L j) ^ 2 ≤ (|(m : ℝ)| / L) ^ 2 := pow_le_pow_left₀ h0w h1w' 2
          _ = ((m : ℝ) / L) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      · exact h1w
    -- combine
    have hgm : 0 ≤ gA m := le_trans (by positivity) (hg m)
    have hkey : (1 - wt N Λ₀ L j) ^ 2 * A ^ 4 ≤ W4 E s gA Λ₀ L q m := by
      unfold W4
      have hE4 : 0 ≤ E ^ 4 := by positivity
      have hp0 : 0 ≤ (1 - wt N Λ₀ L j) ^ 2 := sq_nonneg _
      calc (1 - wt N Λ₀ L j) ^ 2 * A ^ 4 ≤ (1 - wt N Λ₀ L j) ^ 2 * (8 * (u ^ 4 + E ^ 4)) :=
            mul_le_mul_of_nonneg_left hA4 hp0
        _ = 8 * ((1 - wt N Λ₀ L j) ^ 2 * u ^ 4) + 8 * ((1 - wt N Λ₀ L j) ^ 2 * E ^ 4) := by ring
        _ ≤ 8 * (phiW Λ₀ L q m * (s q * gA m)) + 8 * (1 * E ^ 4) := by
            have h1 := mul_le_mul hphi hu4 (by positivity) (phiW_nonneg Λ₀ L q m)
            have h2 : (1 - wt N Λ₀ L j) ^ 2 * E ^ 4 ≤ 1 * E ^ 4 := mul_le_mul_of_nonneg_right h1w hE4
            linarith
        _ = 8 * E ^ 4 + 8 * s q * phiW Λ₀ L q m * gA m := by ring
    calc (1 - wt N Λ₀ L j) ^ 2 * (A ^ 4 * B4) = ((1 - wt N Λ₀ L j) ^ 2 * A ^ 4) * B4 := by ring
      _ ≤ W4 E s gA Λ₀ L q m * B4 := mul_le_mul_of_nonneg_right hkey hB0
      _ ≤ Vgen N Λ (fun q => ⌊(N : ℝ) * δ q⌋₊) (W4 E s gA Λ₀ L) j * B4 :=
          mul_le_mul_of_nonneg_right hV hB0
      _ ≤ _ := by
          have : 0 ≤ Umin * (A ^ 2 * B4) := by positivity
          linarith
  · -- minor arc
    have hm := hminor α q a' hq0 hqK hcop hβK hmaj
    calc (1 - wt N Λ₀ L j) ^ 2 * (A ^ 4 * B4) ≤ 1 * (A ^ 4 * B4) :=
          mul_le_mul_of_nonneg_right h1w (by positivity)
      _ = A ^ 2 * (A ^ 2 * B4) := by ring
      _ ≤ Umin * (A ^ 2 * B4) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := by linarith

/-- **Mean square of the error.** -/
theorem err_total (a₁ a₂ : ℤ) (R N Λ Λ₀ L K : ℕ) (hN0 : 0 < N)
    (hdivΛ : ∀ q, 1 ≤ q → q ≤ Λ → q ∣ N) (hΛ₀Λ : Λ₀ ≤ Λ) (hsep : 2 * L * Λ₀ ^ 2 < N) (hK : 0 < K)
    (δ : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (happrox : ∀ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q → q ≤ Λ → IsCoprime a (q : ℤ) → |β| ≤ δ q →
      ‖fA a₁ a₂ ((a : ℝ) / q + β) - Scomp q a * fA a₁ a₂ β‖ ≤ E)
    (s : ℕ → ℝ) (hs0 : ∀ q, 0 ≤ s q)
    (hs : ∀ (q : ℕ) (a : ℤ), 0 < q → IsCoprime a (q : ℤ) → ‖Scomp q a‖ ^ 4 ≤ s q)
    (gA : ℤ → ℝ) (hg : ∀ m : ℤ, ‖fA a₁ a₂ ((m : ℝ) / N)‖ ^ 4 ≤ gA m)
    (Umin : ℝ) (hU0 : 0 ≤ Umin) (hminor : ∀ (α : ℝ) (q : ℕ) (a : ℤ), 0 < q → q ≤ K →
      IsCoprime a (q : ℤ) → |α - a / q| ≤ 1 / (q * ((K : ℝ) + 1)) →
      ¬ (q ≤ Λ ∧ |α - a / q| ≤ δ q) → ‖fA a₁ a₂ α‖ ^ 2 ≤ Umin) :
    ∑ n ∈ range N, ‖Ew4 a₁ a₂ R N Λ₀ L n‖ ^ 2 ≤
      (1 / (N : ℝ)) * (Umin * ∑ j ∈ range N, ‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4 +
        ∑ q ∈ Icc 1 Λ, q * (∑ m ∈ Icc (-((⌊(N : ℝ) * δ q⌋₊ : ℕ) : ℤ)) (⌊(N : ℝ) * δ q⌋₊),
          W4 E s gA Λ₀ L q m) * cntW R q) := by
  rw [Ew4_parseval a₁ a₂ R N Λ₀ L hN0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hW : ∀ q m, 0 ≤ W4 E s gA Λ₀ L q m := by
    intro q m; unfold W4
    have := hs0 q; have := phiW_nonneg Λ₀ L q m
    have hgm : 0 ≤ gA m := le_trans (by positivity) (hg m)
    positivity
  have hV := sum_Vgen_le N Λ R (fun q => ⌊(N : ℝ) * δ q⌋₊) (W4 E s gA Λ₀ L) hW hN0
    (fun q hq => hdivΛ q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2)
  calc _ ≤ ∑ j ∈ range N, (Umin * (‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4) +
        Vgen N Λ (fun q => ⌊(N : ℝ) * δ q⌋₊) (W4 E s gA Λ₀ L) j * ‖fQ ((j : ℝ) / N) R‖ ^ 4) :=
        sum_le_sum fun j hj => err_pointwise a₁ a₂ R N Λ Λ₀ L K hN0 hdivΛ hΛ₀Λ hsep hK δ E hE
          happrox s hs0 hs gA hg Umin hU0 hminor j (mem_range.mp hj)
    _ = _ := by rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add le_rfl hV

end Weyl

#print axioms Weyl.err_total
