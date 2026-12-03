import Proofs.TailBound

/-!
# The singular series is large for most `n`

With `Q₀ = Q₁!` (so every `q ≤ Q₁` divides `Q₀`) and `Q₀ ≤ P`:

  𝔖_P(n) = LD(Q₀, n) + Tail(n),  LD(Q₀, n) ≥ c₀ = Q₀/(6Q₀)⁵,  Tail(n) = ∑_{q ∤ Q₀} S(q, a)⁵ e(−an/q).

Over a block of `H` consecutive `n`, `∑ |Tail(n)|² ≤ H·η + P⁶/2`, where `η` bounds
`∑_{Q₁ < q ≤ P} g(q)`. So `|𝔖_P(n)| < c₀/2` for at most `(H·η + P⁶/2)/(c₀/2)²` of them.
-/

namespace Weyl

open Complex Finset

lemma Fr_card (P : ℕ) : (Fr P).card ≤ P ^ 2 := by
  calc (Fr P).card ≤ (Icc 1 P ×ˢ range P).card := card_filter_le _ _
    _ = P ^ 2 := by simp [sq]

/-- `∑_{p ∈ Fr P, q ∤ Q₀} |S(p)|¹⁰ ≤ ∑_{Q₁ < q ≤ P} g(q)` when `Q₀ = Q₁!`. -/
lemma tail_sum_le (P Q₁ : ℕ) :
    ∑ p ∈ (Fr P).filter (fun p => ¬ p.1 ∣ Q₁.factorial), ‖Scomp p.1 p.2‖ ^ 10 ≤
      ∑ q ∈ Ioc Q₁ P, gq q := by
  set G := (Fr P).filter (fun p => ¬ p.1 ∣ Q₁.factorial)
  have hmaps : ∀ p ∈ G, p.1 ∈ Ioc Q₁ P := by
    intro p hp
    simp only [G, Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
    obtain ⟨⟨⟨⟨hq1, hqP⟩, -⟩, -, -⟩, hnd⟩ := hp
    simp only [mem_Ioc]
    refine ⟨?_, hqP⟩
    by_contra h
    push Not at h
    exact hnd (Nat.dvd_factorial hq1 h)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := by have := (mem_Ioc.mp hq).1; omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpt : ∀ p ∈ G.filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 10 ≤ gq q / q := by
    intro p hp
    simp only [G, Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
    have hq1 : 1 ≤ p.1 := hp.1.1.1.1.1
    have hcop : Nat.Coprime p.2 p.1 := hp.1.1.2.2
    have hpq : p.1 = q := hp.2
    have hcop' : IsCoprime (p.2 : ℤ) (p.1 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have := S10_bound p.1 hq1 p.2 hcop'
    try simp only [Int.cast_natCast] at this
    rw [hpq] at this ⊢
    rw [le_div_iff₀ hqr]; linarith
  have hcard : (G.filter (fun p => p.1 = q)).card ≤ q := by
    have hsub : G.filter (fun p => p.1 = q) ⊆ {q} ×ˢ range q := by
      intro p hp
      simp only [G, Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
      have hlt : p.2 < p.1 := hp.1.1.2.1
      have hpq : p.1 = q := hp.2
      simp only [mem_product, mem_singleton, mem_range]; exact ⟨hpq, hpq ▸ hlt⟩
    calc _ ≤ ({q} ×ˢ range q).card := card_le_card hsub
      _ = q := by simp
  calc ∑ p ∈ G.filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 10
      ≤ ∑ _p ∈ G.filter (fun p => p.1 = q), gq q / q := sum_le_sum hpt
    _ = (G.filter (fun p => p.1 = q)).card * (gq q / q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q * (gq q / q) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        exact div_nonneg (gq_nonneg q) hqr.le
    _ = gq q := by field_simp

set_option maxHeartbeats 1000000 in
/-- **The singular series is large for most `n`.** -/
theorem SS_most (P Q₁ : ℕ) (hQP : Q₁.factorial ≤ P) (η : ℝ) (hη : ∑ q ∈ Ioc Q₁ P, gq q ≤ η)
    (A H : ℕ) (hH : 1 ≤ H) :
    (#{n ∈ Ico A (A + H) | ‖SS P n‖ < ((Q₁.factorial : ℝ) / (6 * Q₁.factorial) ^ 5) / 2} : ℝ) *
      (((Q₁.factorial : ℝ) / (6 * Q₁.factorial) ^ 5) / 2) ^ 2 ≤ H * η + (P : ℝ) ^ 6 / 2 := by
  set Q₀ := Q₁.factorial
  have hQ0 : 0 < Q₀ := Nat.factorial_pos _
  set c₀ : ℝ := (Q₀ : ℝ) / (6 * Q₀) ^ 5
  have hc0 : 0 < c₀ := by positivity
  have hP : 0 < P := lt_of_lt_of_le hQ0 hQP
  set G := (Fr P).filter (fun p => ¬ p.1 ∣ Q₀)
  -- the tail as a trigonometric polynomial
  set T : ℕ → ℂ := fun n => ∑ p ∈ G, Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1 * n))
  have hsplit : ∀ n, SS P n = LD Q₀ n + T n := by
    intro n
    rw [SS, LD_eq_SS P Q₀ n hQ0 hQP, ← sum_filter_add_sum_filter_not (Fr P) (fun p => p.1 ∣ Q₀)]
  -- variance of the tail over the block
  have hvar : ∑ n ∈ Ico A (A + H), ‖T n‖ ^ 2 ≤ H * η + (P : ℝ) ^ 6 / 2 := by
    have hη0 : (0 : ℝ) < 1 / (P : ℝ) ^ 2 := by positivity
    have hsep : ∀ p ∈ G, ∀ p' ∈ G, p ≠ p' →
        1 / (P : ℝ) ^ 2 ≤ nd (-((p.2 : ℝ) / p.1) - -((p'.2 : ℝ) / p'.1)) := by
      intro p hp p' hp' hne
      have hpF := (mem_filter.mp hp).1
      have hp'F := (mem_filter.mp hp').1
      have h := Fr_sep P p p' hpF hp'F hne
      rw [show -((p.2 : ℝ) / p.1) - -((p'.2 : ℝ) / p'.1) = -((p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1) by
        ring, nd_neg]
      refine le_trans ?_ h
      simp only [Fr, mem_filter, mem_product, mem_Icc] at hpF hp'F
      apply one_div_le_one_div_of_le (by
        have : (1 : ℝ) ≤ p.1 := by exact_mod_cast hpF.1.1.1
        have : (1 : ℝ) ≤ p'.1 := by exact_mod_cast hp'F.1.1.1
        positivity)
      have h1 : (p.1 : ℝ) ≤ P := by exact_mod_cast hpF.1.1.2
      have h2 : (p'.1 : ℝ) ≤ P := by exact_mod_cast hp'F.1.1.2
      rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hls := large_sieve_easy G (fun p => Scomp p.1 p.2 ^ 5) (fun p => -((p.2 : ℝ) / p.1))
      (1 / (P : ℝ) ^ 2) hη0 hsep (A : ℤ) ((A + H - 1 : ℕ) : ℤ)
    -- rewrite the ℤ-block as the ℕ-block
    have hblock : ∑ n ∈ Ico A (A + H), ‖T n‖ ^ 2 = ∑ n ∈ Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ),
        ‖∑ p ∈ G, Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1) * n)‖ ^ 2 := by
      rw [show Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ) = (Ico A (A + H)).image (fun n : ℕ => (n : ℤ)) by
        ext z; simp only [mem_Icc, mem_image, mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨z.toNat, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega,
        sum_image (fun a _ b _ h => by exact_mod_cast h)]
      refine sum_congr rfl fun n _ => ?_
      simp only [T, Int.cast_natCast, neg_mul]
    rw [hblock]
    refine le_trans hls ?_
    have hcard : ((Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ)).card : ℝ) = H := by
      rw [Int.card_Icc]
      have : (((A + H - 1 : ℕ) : ℤ) + 1 - A).toNat = H := by omega
      rw [this]
    rw [hcard]
    have hS1 : ∀ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ≤ 1 := by
      intro p hp
      have hpF := (mem_filter.mp hp).1
      simp only [Fr, mem_filter, mem_product, mem_Icc] at hpF
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_Scomp_le _ hpF.1.1.1 _)
    have h10 : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ^ 2 ≤ η := by
      have : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ^ 2 = ∑ p ∈ G, ‖Scomp p.1 p.2‖ ^ 10 := by
        refine sum_congr rfl fun p _ => ?_; rw [norm_pow, ← pow_mul]
      rw [this]; exact le_trans (tail_sum_le P Q₁) hη
    have hsum1 : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ≤ (P : ℝ) ^ 2 := by
      calc ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ≤ ∑ _p ∈ G, (1 : ℝ) := sum_le_sum hS1
        _ = G.card := by simp
        _ ≤ (Fr P).card := by exact_mod_cast card_filter_le _ _
        _ ≤ (P : ℝ) ^ 2 := by exact_mod_cast Fr_card P
    have hsum0 : 0 ≤ ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hsq : (∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖) ^ 2 ≤ ((P : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hsum0 hsum1 2
    have hHr : (0 : ℝ) ≤ H := by positivity
    calc (H : ℝ) * ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ^ 2 + 1 / (2 * (1 / (P : ℝ) ^ 2)) *
          (∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖) ^ 2
        ≤ H * η + 1 / (2 * (1 / (P : ℝ) ^ 2)) * ((P : ℝ) ^ 2) ^ 2 := by
          gcongr
      _ = H * η + (P : ℝ) ^ 6 / 2 := by field_simp
  -- Chebyshev
  have hlow : ∀ n ∈ Ico A (A + H), ‖SS P n‖ < c₀ / 2 → c₀ / 2 ≤ ‖T n‖ := by
    intro n _ hn
    have hLD := LD_lower Q₀ n hQ0
    have hLDn : c₀ ≤ ‖LD Q₀ n‖ := le_trans hLD.2 (Complex.re_le_norm _)
    have := norm_sub_norm_le (LD Q₀ n) (-T n)
    rw [hsplit n] at hn
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  calc (#{n ∈ Ico A (A + H) | ‖SS P n‖ < c₀ / 2} : ℝ) * (c₀ / 2) ^ 2
      = ∑ n ∈ Ico A (A + H) with ‖SS P n‖ < c₀ / 2, (c₀ / 2) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Ico A (A + H) with ‖SS P n‖ < c₀ / 2, ‖T n‖ ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        have := hlow n (mem_filter.mp hn).1 (mem_filter.mp hn).2
        exact pow_le_pow_left₀ (by positivity) this 2
    _ ≤ ∑ n ∈ Ico A (A + H), ‖T n‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ H * η + (P : ℝ) ^ 6 / 2 := hvar

end Weyl

#print axioms Weyl.SS_most
