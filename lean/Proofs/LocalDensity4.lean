import Proofs.Mordell8

/-!
# The four-variable singular series and local density

`𝔖⁴_P(n) = ∑_{a/q, q ≤ P} S(q, a)⁴·e(−an/q)`, the local density
`LD₄(Q₀, n) = ∑_{b<Q₀} S(Q₀, b)⁴·e(−bn/Q₀) = Q₀·#{r ∈ [0,6Q₀)⁴ : Q₀ ∣ ΣQ(r) − n}/(6Q₀)⁴`,
its identification with the part of `𝔖⁴_P` with denominators dividing `Q₀`, the multiplicativity
of `A⁴_q(n)`, and the factorisation `𝔖⁴_P = LD₄(M₁)·Σ₂ + Bad`.
-/

namespace Weyl

open Complex Finset

/-- The truncated four-variable singular series. -/
noncomputable def SS4 (P n : ℕ) : ℂ :=
  ∑ p ∈ Fr P, Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1 * n))

/-- The local density sum `∑_{b<Q₀} S(Q₀, b)⁴·e(−bn/Q₀)`. -/
noncomputable def LD4 (Q₀ n : ℕ) : ℂ :=
  ∑ b ∈ range Q₀, Scomp Q₀ b ^ 4 * e (-((b : ℝ) / Q₀ * n))

/-- 4-tuples of residues mod `6Q₀`. -/
abbrev Res4 (Q₀ : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => range (6 * Q₀)

/-- **Exact count.** `LD4(Q₀, n) = Q₀/(6Q₀)⁴ · #{r : Q₀ ∣ ΣQ(r) − n}`. -/
theorem LD4_eq (Q₀ n : ℕ) (hQ : 0 < Q₀) :
    LD4 Q₀ n = ((Q₀ : ℝ) / (6 * Q₀) ^ 4 *
      #{r ∈ Res4 Q₀ | (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n} : ℝ) := by
  have hpow : ∀ b : ℕ, Scomp Q₀ b ^ 4 = (1 / (6 * Q₀ : ℂ)) ^ 4 *
      ∑ r ∈ Res4 Q₀, e ((b : ℝ) / Q₀ * ((∑ i, Q (r i) : ℤ) : ℝ)) := by
    intro b
    rw [Scomp, mul_pow]
    congr 1
    rw [← Fin.prod_const, prod_univ_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← e_sum]; congr 1; push_cast; rw [mul_sum]
  unfold LD4
  simp only [hpow, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  have hinner : ∀ r ∈ Res4 Q₀, ∑ b ∈ range Q₀, e ((b : ℝ) / Q₀ * ((∑ i, Q (r i) : ℤ) : ℝ)) *
      e (-((b : ℝ) / Q₀ * n)) = if (Q₀ : ℤ) ∣ (∑ i, Q (r i)) - n then (Q₀ : ℂ) else 0 := by
    intro r _
    rw [← orth Q₀ hQ]
    refine sum_congr rfl fun b _ => ?_
    rw [← e_add]; congr 1; push_cast; ring
  rw [sum_congr rfl hinner, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Lowest terms.** If `Q₀ ≤ P`, then `LD4(Q₀, n)` is the part of the truncated singular series
with denominators dividing `Q₀`. -/
theorem LD4_eq_SS (P Q₀ n : ℕ) (hQ : 0 < Q₀) (hQP : Q₀ ≤ P) :
    LD4 Q₀ n = ∑ p ∈ (Fr P).filter (fun p => p.1 ∣ Q₀),
      Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1 * n)) := by
  unfold LD4
  refine sum_nbij' (fun b => (Q₀ / Nat.gcd b Q₀, b / Nat.gcd b Q₀)) (fun p => p.2 * (Q₀ / p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    have hb' := mem_range.mp hb
    have hg : 0 < Nat.gcd b Q₀ := Nat.gcd_pos_of_pos_right _ hQ
    have hgQ : Nat.gcd b Q₀ ∣ Q₀ := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd b Q₀ ∣ b := Nat.gcd_dvd_left _ _
    have hq1 : 1 ≤ Q₀ / Nat.gcd b Q₀ := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg
    have hqle : Q₀ / Nat.gcd b Q₀ ≤ Q₀ := Nat.div_le_self _ _
    have hlt : b / Nat.gcd b Q₀ < Q₀ / Nat.gcd b Q₀ :=
      Nat.div_lt_div_of_lt_of_dvd hgQ hb'
    simp only [coe_filter, Fr, mem_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨⟨⟨hq1, le_trans hqle hQP⟩, by omega⟩, hlt, ?_⟩, Nat.div_dvd_of_dvd hgQ⟩
    exact Nat.coprime_div_gcd_div_gcd hg
  · intro p hp
    simp only [coe_filter, Fr, mem_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨hq1, -⟩, -⟩, hlt, -⟩, hdvd⟩ := hp
    rw [mem_range]
    obtain ⟨u, hu⟩ := hdvd
    rw [hu, Nat.mul_div_cancel_left _ (by omega)]
    have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with h | h
                           · subst h; simp at hu; omega
                           · exact h
    exact Nat.mul_lt_mul_of_pos_right hlt hu0
  · intro b hb
    have hg : 0 < Nat.gcd b Q₀ := Nat.gcd_pos_of_pos_right _ hQ
    have hgQ : Nat.gcd b Q₀ ∣ Q₀ := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd b Q₀ ∣ b := Nat.gcd_dvd_left _ _
    simp only
    rw [Nat.div_div_self hgQ (by omega), Nat.div_mul_cancel hgb]
  · intro p hp
    simp only [coe_filter, Fr, mem_filter, mem_product, mem_Icc, mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨hq1, -⟩, -⟩, -, hcop⟩, hdvd⟩ := hp
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : 0 < u := by rcases Nat.eq_zero_or_pos u with h | h
                           · subst h; simp at hu; omega
                           · exact h
    have hQu : Q₀ / p.1 = u := by rw [hu, Nat.mul_div_cancel_left _ (by omega)]
    simp only [hQu]
    have hg : Nat.gcd (p.2 * u) Q₀ = u := by
      rw [hu, mul_comm p.1 u, mul_comm u p.1, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    rw [hg, hu, Nat.mul_div_cancel _ hu0, Nat.mul_div_cancel _ hu0]
  · intro b hb
    have hb' := mem_range.mp hb
    have hg : 0 < Nat.gcd b Q₀ := Nat.gcd_pos_of_pos_right _ hQ
    have hgQ : Nat.gcd b Q₀ ∣ Q₀ := Nat.gcd_dvd_right _ _
    have hgb : Nat.gcd b Q₀ ∣ b := Nat.gcd_dvd_left _ _
    have hq0 : 0 < Q₀ / Nat.gcd b Q₀ := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg
    have hfrac : (b : ℝ) / Q₀ = ((b / Nat.gcd b Q₀ : ℕ) : ℝ) / ((Q₀ / Nat.gcd b Q₀ : ℕ) : ℝ) := by
      have hg' : (Nat.gcd b Q₀ : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      rw [Nat.cast_div hgb hg', Nat.cast_div hgQ hg']
      field_simp
    simp only
    rw [Scomp_scale (Q₀ / Nat.gcd b Q₀) Q₀ (b / Nat.gcd b Q₀) b hq0 (Nat.div_dvd_of_dvd hgQ) hQ hfrac,
      hfrac]

/-- The denominator-`q` part of the four-variable singular series. -/
noncomputable def Aq4 (q n : ℕ) : ℂ := ∑ a ∈ U q, Scomp q a ^ 4 * e (-((a : ℝ) / q * n))

/-- **Multiplicativity.** For `gcd(6q₁, q₂) = 1`: `A_{q₁q₂}(n) = A_{q₁}(n)·A_{q₂}(n)`. -/
theorem Aq4_mul (q₁ q₂ n : ℕ) (h1 : 0 < q₁) (h2 : 0 < q₂) (hco : Nat.Coprime (6 * q₁) q₂) :
    Aq4 (q₁ * q₂) n = Aq4 q₁ n * Aq4 q₂ n := by
  have hc : Nat.Coprime q₁ q₂ := Nat.Coprime.coprime_dvd_left (dvd_mul_left q₁ 6) hco
  set M := q₁ * q₂
  have hM : 0 < M := Nat.mul_pos h1 h2
  set φ : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % M
  have hmaps : ∀ p ∈ U q₁ ×ˢ U q₂, φ p ∈ U M := by
    intro p hp
    simp only [mem_product, mem_filter, mem_range] at hp
    obtain ⟨⟨ha1, hc1⟩, ⟨ha2, hc2⟩⟩ := hp
    simp only [mem_filter, mem_range, φ]
    refine ⟨Nat.mod_lt _ hM, ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, ← Nat.Coprime]
    show Nat.Coprime (q₁ * q₂) (p.1 * q₂ + p.2 * q₁)
    rw [Nat.coprime_mul_iff_left]
    constructor
    · rw [Nat.coprime_add_mul_right_right]
      exact Nat.Coprime.mul_right hc1 hc
    · rw [add_comm, Nat.coprime_add_mul_right_right]
      exact Nat.Coprime.mul_right hc2 hc.symm
  have hinj : Set.InjOn φ ↑(U q₁ ×ˢ U q₂) := by
    intro p hp p' hp' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range] at hp hp'
    have hd : (M : ℤ) ∣ ((p'.1 * q₂ + p'.2 * q₁ : ℕ) : ℤ) - ((p.1 * q₂ + p.2 * q₁ : ℕ) : ℤ) :=
      (Nat.modEq_iff_dvd).mp he
    push_cast at hd
    have hM' : (M : ℤ) = q₁ * q₂ := by simp [M]
    rw [hM'] at hd
    have hd1 : (q₁ : ℤ) ∣ (p'.1 - p.1) * q₂ := by
      have := dvd_trans (dvd_mul_right (q₁ : ℤ) q₂) hd
      have e : ((p'.1 : ℤ) * q₂ + p'.2 * q₁ - (p.1 * q₂ + p.2 * q₁)) = (p'.1 - p.1) * q₂ + (p'.2 - p.2) * q₁ := by ring
      rw [e] at this
      exact (dvd_add_left (dvd_mul_left _ _)).mp this
    have hd2 : (q₂ : ℤ) ∣ (p'.2 - p.2) * q₁ := by
      have := dvd_trans (dvd_mul_left (q₂ : ℤ) q₁) hd
      have e : ((p'.1 : ℤ) * q₂ + p'.2 * q₁ - (p.1 * q₂ + p.2 * q₁)) = (p'.2 - p.2) * q₁ + (p'.1 - p.1) * q₂ := by ring
      rw [e] at this
      exact (dvd_add_left (dvd_mul_left _ _)).mp this
    have hcz : IsCoprime (q₁ : ℤ) q₂ := Nat.isCoprime_iff_coprime.mpr hc
    have e1 : (q₁ : ℤ) ∣ (p'.1 - p.1) := hcz.dvd_of_dvd_mul_right hd1
    have e2 : (q₂ : ℤ) ∣ (p'.2 - p.2) := hcz.symm.dvd_of_dvd_mul_right hd2
    have f1 : p.1 = p'.1 := by
      obtain ⟨t, ht⟩ := e1
      have : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (q₁ : ℤ) * t ≤ -q₁ := by nlinarith
          omega
        · have : (q₁ : ℤ) ≤ q₁ * t := by nlinarith
          omega
      rw [this, mul_zero] at ht; omega
    have f2 : p.2 = p'.2 := by
      obtain ⟨t, ht⟩ := e2
      have : t = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (q₂ : ℤ) * t ≤ -q₂ := by nlinarith
          omega
        · have : (q₂ : ℤ) ≤ q₂ * t := by nlinarith
          omega
      rw [this, mul_zero] at ht; omega
    exact Prod.ext f1 f2
  have himg : (U q₁ ×ˢ U q₂).image φ = U M := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      exact hmaps p hp
    · rw [card_image_of_injOn hinj, card_product, ← Nat.totient_eq_card_coprime,
        ← Nat.totient_eq_card_coprime, ← Nat.totient_eq_card_coprime, Nat.totient_mul hc]
  unfold Aq4
  rw [← himg, sum_image hinj, sum_product, sum_mul_sum]
  refine sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => ?_
  simp only [φ]
  rw [Scomp_mod, e_frac_mod M _ n hM]
  have hS := Scomp_mul q₁ q₂ h1 h2 hco (a₁ : ℤ) (a₂ : ℤ)
  have hcast : ((a₁ * q₂ + a₂ * q₁ : ℕ) : ℤ) = (a₁ : ℤ) * q₂ + (a₂ : ℤ) * q₁ := by push_cast; ring
  rw [hcast, hS, mul_pow]
  have he : e (-(((a₁ * q₂ + a₂ * q₁ : ℕ) : ℝ) / M * n)) =
      e (-((a₁ : ℝ) / q₁ * n)) * e (-((a₂ : ℝ) / q₂ * n)) := by
    rw [← e_add]; congr 1
    have hq1r : (q₁ : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
    have hq2r : (q₂ : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    simp only [M]; push_cast; field_simp; ring
  rw [he]
  push_cast
  ring

lemma SS4_eq_Aq4 (P n : ℕ) : SS4 P n = ∑ q ∈ Icc 1 P, Aq4 q n := by
  have h := Fr_regroup P (Icc 1 P) subset_rfl (fun p => Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1 * n)))
  rw [show (Fr P).filter (fun p => p.1 ∈ Icc 1 P) = Fr P by
    apply filter_true_of_mem
    intro p hp
    simp only [Fr, mem_filter, mem_product] at hp
    exact hp.1.1] at h
  rw [SS4, h]; rfl

lemma LD4_eq_Aq4 (M n : ℕ) (hM : 0 < M) : LD4 M n = ∑ q ∈ M.divisors, Aq4 q n := by
  rw [LD4_eq_SS M M n hM le_rfl]
  have hsub : M.divisors ⊆ Icc 1 M := by
    intro q hq
    have := Nat.mem_divisors.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos this.1 hM, Nat.le_of_dvd hM this.1⟩
  have h := Fr_regroup M M.divisors hsub (fun p => Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1 * n)))
  rw [show (Fr M).filter (fun p => p.1 ∈ M.divisors) = (Fr M).filter (fun p => p.1 ∣ M) by
    apply filter_congr
    intro p hp
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
    rw [Nat.mem_divisors]; exact ⟨fun h => h.1, fun h => ⟨h, hM.ne'⟩⟩] at h
  rw [h]; rfl

/-- **Factorisation.** `𝔖_P(n) = LD4(M₁, n)·Σ₂(n) + ∑_{q ∈ [1,P] \ Good} A_q(n)`. -/
theorem SS4_factor (P M₁ n : ℕ) (hM : 0 < M₁) (h6 : 6 ∣ M₁) :
    SS4 P n = LD4 M₁ n * ∑ q ∈ Rough P M₁, Aq4 q n + ∑ q ∈ Icc 1 P \ Good P M₁, Aq4 q n := by
  have hsub : Good P M₁ ⊆ Icc 1 P := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [mem_product, Nat.mem_divisors, mem_filter, mem_Icc] at hp
    have h1 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hM
    have h2 : p.1 ≤ M₁ := Nat.le_of_dvd hM hp.1.1
    have h3 : p.2 * M₁ ≤ P := by have := Nat.div_mul_le_self P M₁; nlinarith [hp.2.1.2]
    simp only [mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h1.ne' (by omega))
    · nlinarith
  rw [SS4_eq_Aq4, ← sum_sdiff hsub, add_comm, LD4_eq_Aq4 M₁ n hM, sum_mul_sum, ← sum_product']
  congr 1
  rw [sum_image (good_inj P M₁ hM)]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_product, Nat.mem_divisors, mem_filter, mem_Icc] at hp
  have h1 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hM
  have hco : Nat.Coprime (6 * p.1) p.2 := by
    have hdvd : 6 * p.1 ∣ M₁ * M₁ := Nat.mul_dvd_mul h6 hp.1.1
    have hc2 : Nat.Coprime (M₁ * M₁) p.2 :=
      Nat.coprime_mul_iff_left.mpr ⟨hp.2.2.symm, hp.2.2.symm⟩
    exact Nat.Coprime.coprime_dvd_left hdvd hc2
  exact Aq4_mul p.1 p.2 n h1 (by omega) hco


lemma Aq4_one (n : ℕ) : Aq4 1 n = 1 := by
  unfold Aq4 U Scomp
  simp [e]

end Weyl

#print axioms Weyl.LD4_eq
#print axioms Weyl.LD4_eq_SS
#print axioms Weyl.SS4_factor
