import Proofs.Factor

/-!
# Splitting the singular series: small primes × rough part

For `M₁` with `6 ∣ M₁` and `M₁ ≤ P`, let `R` be the `q₂ ≤ P/M₁` coprime to `M₁`. Then

  𝔖_P(n) = LD(M₁, n)·Σ₂(n) + Bad(n),   Σ₂(n) = ∑_{q₂ ∈ R} A_{q₂}(n),

where `Bad(n)` collects the denominators `q ≤ P` that are not `q₁q₂` with `q₁ ∣ M₁`, `q₂ ∈ R`.
For `M₁ = (Q₂!)^k` every such bad `q` exceeds `min(k, P/M₁)`.
-/

namespace Weyl

open Complex Finset

/-- The `M`-part of `q`: `gcd(q, M^q)`; the rest `q / gcd(q, M^q)` is coprime to `M`. -/
lemma split_coprime (q M : ℕ) (hq : 0 < q) (hM : 0 < M) :
    Nat.Coprime (q / Nat.gcd q (M ^ q)) M := by
  set g := Nat.gcd q (M ^ q)
  have hg : g ∣ q := Nat.gcd_dvd_left _ _
  have hq0 : q ≠ 0 := hq.ne'
  have hMq : M ^ q ≠ 0 := pow_ne_zero _ hM.ne'
  apply Nat.coprime_of_dvd
  intro p hp hpq hpM
  have hqg0 : q / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hg) (Nat.gcd_pos_of_pos_left _ hq)).ne'
  have h1 := (hp.dvd_iff_one_le_factorization hqg0).mp hpq
  have h2 := (hp.dvd_iff_one_le_factorization hM.ne').mp hpM
  rw [Nat.factorization_div hg] at h1
  have hgf : g.factorization p = min (q.factorization p) ((M ^ q).factorization p) := by
    rw [Nat.factorization_gcd hq0 hMq]; rfl
  rw [Nat.factorization_pow] at hgf
  have hlt := Nat.factorization_lt p hq0
  simp only [Finsupp.smul_apply, smul_eq_mul] at hgf
  have : q.factorization p ≤ q * M.factorization p := by nlinarith
  rw [min_eq_left this] at hgf
  simp only [Finsupp.coe_tsub, Pi.sub_apply] at h1
  omega

/-- If `q ≤ k` then the `M₁`-part of `q` divides `M₁ = N^k`. -/
lemma split_dvd (q N k : ℕ) (hq : 0 < q) (hN : 0 < N) (hqk : q ≤ k) :
    Nat.gcd q ((N ^ k) ^ q) ∣ N ^ k := by
  set g := Nat.gcd q ((N ^ k) ^ q)
  have hq0 : q ≠ 0 := hq.ne'
  have hNk : N ^ k ≠ 0 := pow_ne_zero _ hN.ne'
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hq).ne'
  rw [← Nat.factorization_le_iff_dvd hg0 hNk]
  intro p
  have hgf : g.factorization p ≤ q.factorization p := by
    rw [Nat.factorization_gcd hq0 (pow_ne_zero _ hNk)]; exact inf_le_left
  have hlt := Nat.factorization_lt p hq0
  by_cases hp : (N ^ k).factorization p = 0
  · have : g.factorization p ≤ ((N ^ k) ^ q).factorization p := by
      rw [Nat.factorization_gcd hq0 (pow_ne_zero _ hNk)]; exact inf_le_right
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp, mul_zero] at this
    rw [hp]; omega
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp ⊢
    have : 1 ≤ N.factorization p := by
      rcases Nat.eq_zero_or_pos (N.factorization p) with h | h
      · rw [h, mul_zero] at hp; exact absurd rfl hp
      · exact h
    nlinarith

/-- The rough denominators: `q₂ ≤ P/M₁` coprime to `M₁`. -/
abbrev Rough (P M₁ : ℕ) : Finset ℕ := (Icc 1 (P / M₁)).filter (fun q => Nat.Coprime q M₁)

/-- The good denominators `q₁q₂`. -/
abbrev Good (P M₁ : ℕ) : Finset ℕ := (M₁.divisors ×ˢ Rough P M₁).image (fun p => p.1 * p.2)

lemma good_inj (P M₁ : ℕ) (hM : 0 < M₁) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(M₁.divisors ×ˢ Rough P M₁) := by
  intro p hp p' hp' he
  simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors, mem_filter, mem_Icc] at hp hp'
  simp only at he
  -- p.1 = gcd(p.1 p.2, M₁)
  have key : ∀ a b : ℕ, a ∣ M₁ → Nat.Coprime b M₁ → Nat.gcd (a * b) M₁ = a := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := ha
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
    conv_lhs => rw [hc]
    rw [Nat.gcd_mul_left]
    have : Nat.Coprime b c := Nat.Coprime.coprime_dvd_right ⟨a, by rw [hc]; ring⟩ hb
    rw [this.gcd_eq_one, mul_one]
  have h1 := key p.1 p.2 hp.1.1 hp.2.2
  have h2 := key p'.1 p'.2 hp'.1.1 hp'.2.2
  have e1 : p.1 = p'.1 := by rw [← h1, ← h2, he]
  have hp10 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hM
  have e2 : p.2 = p'.2 := by
    rw [e1] at he; exact Nat.eq_of_mul_eq_mul_left (by rw [← e1]; exact hp10) he
  exact Prod.ext e1 e2

/-- **Factorisation.** `𝔖_P(n) = LD(M₁, n)·Σ₂(n) + ∑_{q ∈ [1,P] \ Good} A_q(n)`. -/
theorem SS_factor (P M₁ n : ℕ) (hM : 0 < M₁) (h6 : 6 ∣ M₁) :
    SS P n = LD M₁ n * ∑ q ∈ Rough P M₁, Aq q n + ∑ q ∈ Icc 1 P \ Good P M₁, Aq q n := by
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
  rw [SS_eq_Aq, ← sum_sdiff hsub, add_comm, LD_eq_Aq M₁ n hM, sum_mul_sum, ← sum_product']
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
  exact Aq_mul p.1 p.2 n h1 (by omega) hco

/-- For `M₁ = N^k` with `k ≤ P/M₁`, every bad denominator exceeds `k`. -/
lemma bad_large (P N k q : ℕ) (hN : 0 < N) (hkP : k ≤ P / N ^ k)
    (hq : q ∈ Icc 1 P \ Good P (N ^ k)) : k < q := by
  by_contra h
  push Not at h
  rw [mem_sdiff, mem_Icc] at hq
  obtain ⟨⟨hq1, -⟩, hng⟩ := hq
  apply hng
  set g := Nat.gcd q ((N ^ k) ^ q)
  have hg : g ∣ q := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hq1
  refine mem_image.mpr ⟨(g, q / g), ?_, Nat.mul_div_cancel' hg⟩
  simp only [mem_product, Nat.mem_divisors, mem_filter, mem_Icc]
  refine ⟨⟨split_dvd q N k hq1 hN h, (pow_pos hN k).ne'⟩, ⟨?_, ?_⟩,
    split_coprime q (N ^ k) hq1 (pow_pos hN k)⟩
  · exact Nat.div_pos (Nat.le_of_dvd hq1 hg) hg0
  · exact le_trans (Nat.div_le_self _ _) (le_trans h hkP)

end Weyl

#print axioms Weyl.SS_factor
#print axioms Weyl.bad_large
