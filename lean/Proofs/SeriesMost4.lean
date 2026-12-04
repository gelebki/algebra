import Proofs.LocalLower4

/-!
# The four-variable singular series is bounded below for most `n`

The exact analogue of `SS_most_uniform` for `𝔖⁴_P(n) = ∑ S(q, a)⁴·e(−an/q)`: with
`M₁ = (Q₂!)^k`,  `𝔖⁴_P(n) = LD₄(M₁, n)·Σ₂(n) + Bad(n)`, `LD₄(M₁, n) ≥ c = 1/(6·m₀³)`, and the
variances of `Σ₂ − 1` and `Bad` are controlled by the tails of `g₄` (`q·|S(q, a)|⁸ ≤ g₄(q)`,
`g₄` summable, `Proofs/Mordell8.lean`).
-/

namespace Weyl

open Complex Finset

/-- Variance over a block for a sum of `A⁴_q` with all denominators `> Q`. -/
lemma var_block4 (P Q : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc 1 P) (hQ : ∀ q ∈ B, Q < q)
    (A H : ℕ) (hH : 1 ≤ H) :
    ∑ n ∈ Ico A (A + H), ‖∑ q ∈ B, Aq4 q n‖ ^ 2 ≤
      H * ∑ q ∈ Ioc Q P, g4 q + (P : ℝ) ^ 6 / 2 := by
  have hP : 0 < P ∨ B = ∅ := by
    rcases Nat.eq_zero_or_pos P with h | h
    · right; apply eq_empty_of_forall_notMem; intro q hq
      have := mem_Icc.mp (hB hq); omega
    · left; exact h
  set G := (Fr P).filter (fun p => p.1 ∈ B)
  have hreg : ∀ n : ℕ, ∑ q ∈ B, Aq4 q n = ∑ p ∈ G, Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1 * n)) := by
    intro n; rw [Fr_regroup P B hB]; rfl
  rcases hP with hP | hB0
  swap
  · subst hB0
    have h0 : (0 : ℝ) ≤ H * ∑ q ∈ Ioc Q P, g4 q + (P : ℝ) ^ 6 / 2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun q _ => g4_nonneg q)) (by positivity)
    simpa using h0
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
  have hls := large_sieve_easy G (fun p => Scomp p.1 p.2 ^ 4) (fun p => -((p.2 : ℝ) / p.1))
    (1 / (P : ℝ) ^ 2) hη0 hsep (A : ℤ) ((A + H - 1 : ℕ) : ℤ)
  have hblock : ∑ n ∈ Ico A (A + H), ‖∑ q ∈ B, Aq4 q n‖ ^ 2 = ∑ n ∈ Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ),
      ‖∑ p ∈ G, Scomp p.1 p.2 ^ 4 * e (-((p.2 : ℝ) / p.1) * n)‖ ^ 2 := by
    rw [show Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ) = (Ico A (A + H)).image (fun n : ℕ => (n : ℤ)) by
      ext z; simp only [mem_Icc, mem_image, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨z.toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega,
      sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine sum_congr rfl fun n _ => ?_
    rw [hreg]; simp only [Int.cast_natCast, neg_mul]
  rw [hblock]
  refine le_trans hls ?_
  have hcard : ((Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ)).card : ℝ) = H := by
    rw [Int.card_Icc]
    have : (((A + H - 1 : ℕ) : ℤ) + 1 - A).toNat = H := by omega
    rw [this]
  rw [hcard]
  have hS1 : ∀ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ ≤ 1 := by
    intro p hp
    have hpF := (mem_filter.mp hp).1
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hpF
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_Scomp_le _ hpF.1.1.1 _)
  -- the tail
  have h10 : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ ^ 2 ≤ ∑ q ∈ Ioc Q P, g4 q := by
    have : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ ^ 2 = ∑ p ∈ G, ‖Scomp p.1 p.2‖ ^ 8 := by
      refine sum_congr rfl fun p _ => ?_; rw [norm_pow, ← pow_mul]
    rw [this]
    have hmaps : ∀ p ∈ G, p.1 ∈ Ioc Q P := by
      intro p hp
      have h1 := (mem_filter.mp hp).2
      exact mem_Ioc.mpr ⟨hQ _ h1, (mem_Icc.mp (hB h1)).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun q hq => ?_
    have hq0 : 0 < q := by have := (mem_Ioc.mp hq).1; omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hpt : ∀ p ∈ G.filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 8 ≤ g4 q / q := by
      intro p hp
      simp only [G, Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
      have hq1 : 1 ≤ p.1 := hp.1.1.1.1.1
      have hcop : Nat.Coprime p.2 p.1 := hp.1.1.2.2
      have hpq : p.1 = q := hp.2
      have := S8_bound p.1 hq1 p.2 (Nat.isCoprime_iff_coprime.mpr hcop)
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
    calc ∑ p ∈ G.filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 8
        ≤ ∑ _p ∈ G.filter (fun p => p.1 = q), g4 q / q := sum_le_sum hpt
      _ = (G.filter (fun p => p.1 = q)).card * (g4 q / q) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ q * (g4 q / q) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          exact div_nonneg (g4_nonneg q) hqr.le
      _ = g4 q := by field_simp
  have hsum1 : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ ≤ (P : ℝ) ^ 2 := by
    calc ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ ≤ ∑ _p ∈ G, (1 : ℝ) := sum_le_sum hS1
      _ = G.card := by simp
      _ ≤ (Fr P).card := by exact_mod_cast card_filter_le _ _
      _ ≤ (P : ℝ) ^ 2 := by exact_mod_cast Fr_card P
  have hsum0 : 0 ≤ ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hsq : (∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖) ^ 2 ≤ ((P : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum1 2
  calc (H : ℝ) * ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖ ^ 2 + 1 / (2 * (1 / (P : ℝ) ^ 2)) *
        (∑ p ∈ G, ‖Scomp p.1 p.2 ^ 4‖) ^ 2
      ≤ H * ∑ q ∈ Ioc Q P, g4 q + 1 / (2 * (1 / (P : ℝ) ^ 2)) * ((P : ℝ) ^ 2) ^ 2 := by
        gcongr
    _ = H * ∑ q ∈ Ioc Q P, g4 q + (P : ℝ) ^ 6 / 2 := by field_simp

/-- The tail `∑_{Q < q ≤ P} g₄(q)`. -/
noncomputable def Tl4 (Q P : ℕ) : ℝ := ∑ q ∈ Ioc Q P, g4 q

set_option maxHeartbeats 1000000 in
/-- **The four-variable singular series is `≥ c/4` for most `n`**, with `c = 1/(6 m₀³)`,
`m₀ = ∏_{5≤p≤Q₂} p`, `M₁ = (Q₂!)^k`. The exceptional count in a block of length `H` is controlled by the tails beyond
`Q₂` (with constant `4`) and beyond `k` (with constant `16/c²`). -/
theorem SS4_most_uniform (P Q₂ k A H : ℕ) (hQ : 3 ≤ Q₂) (hk : 0 < k) (hH : 1 ≤ H)
    (hkP : k ≤ P / Q₂.factorial ^ k) :
    (#{n ∈ Ico A (A + H) | ‖SS4 P n‖ < 1 / (6 * (m0 Q₂ : ℝ) ^ 3) / 4} : ℝ) ≤
      4 * (H * Tl4 Q₂ P + (P : ℝ) ^ 6 / 2) +
      16 / (1 / (6 * (m0 Q₂ : ℝ) ^ 3)) ^ 2 * (H * Tl4 k P + (P : ℝ) ^ 6 / 2) := by
  set c : ℝ := 1 / (6 * (m0 Q₂ : ℝ) ^ 3) with hc
  have hc0 : 0 < c := by have := m0_pos Q₂; positivity
  set M₁ := Q₂.factorial ^ k with hM₁
  have hM : 0 < M₁ := pow_pos (Nat.factorial_pos _) k
  have h6 : 6 ∣ M₁ :=
    dvd_trans (show 6 ∣ Q₂.factorial from Nat.factorial_dvd_factorial hQ)
      (dvd_pow_self _ hk.ne')
  have hPM : 1 ≤ P / M₁ := le_trans hk hkP
  set R2 := (Rough P M₁).erase 1
  set B := Icc 1 P \ Good P M₁
  have h1R : 1 ∈ Rough P M₁ := by
    simp only [Rough, mem_filter, mem_Icc]; exact ⟨⟨le_rfl, hPM⟩, Nat.coprime_one_left _⟩
  have hsplit : ∀ n, ∑ q ∈ Rough P M₁, Aq4 q n = 1 + ∑ q ∈ R2, Aq4 q n := by
    intro n; rw [← add_sum_erase _ _ h1R, Aq4_one]
  have hR2sub : R2 ⊆ Icc 1 P := by
    intro q hq
    have := (mem_filter.mp (mem_of_mem_erase hq)).1
    rw [mem_Icc] at this ⊢
    exact ⟨this.1, le_trans this.2 (Nat.div_le_self _ _)⟩
  have hR2large : ∀ q ∈ R2, Q₂ < q := by
    intro q hq
    have hne := ne_of_mem_erase hq
    have h := mem_filter.mp (mem_of_mem_erase hq)
    exact rough_large Q₂ k q hk (by have := (mem_Icc.mp h.1).1; omega) h.2
  have hBsub : B ⊆ Icc 1 P := sdiff_subset
  have hBlarge : ∀ q ∈ B, k < q := fun q hq =>
    bad_large P Q₂.factorial k q (Nat.factorial_pos _) hkP hq
  -- pointwise: small SS4 forces a large rough part or a large bad part
  have hpt : ∀ n, ‖SS4 P n‖ < c / 4 →
      (1 / 2 < ‖∑ q ∈ R2, Aq4 q n‖) ∨ (c / 4 < ‖∑ q ∈ B, Aq4 q n‖) := by
    intro n hn
    by_contra hcon
    push Not at hcon
    have hLD : c ≤ ‖LD4 M₁ n‖ := le_trans
      (LD4_lower_uniform M₁ (m0 Q₂) n hM (m0_pos _) (m0_cop _) (m0_dvd _ _ hk)
        (fun p hp hd h5 => m0_primes Q₂ k p hp hd h5))
      (Complex.re_le_norm _)
    have hT : 1 / 2 ≤ ‖1 + ∑ q ∈ R2, Aq4 q n‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(∑ q ∈ R2, Aq4 q n))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith [hcon.1]
    have hfac := SS4_factor P M₁ n hM h6
    rw [hsplit] at hfac
    have : c / 2 ≤ ‖LD4 M₁ n * (1 + ∑ q ∈ R2, Aq4 q n)‖ := by
      rw [norm_mul]
      calc c / 2 = c * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul hLD hT (by norm_num) (norm_nonneg _)
    have h2 := norm_sub_norm_le (LD4 M₁ n * (1 + ∑ q ∈ R2, Aq4 q n)) (-(∑ q ∈ B, Aq4 q n))
    rw [sub_neg_eq_add, norm_neg, ← hfac] at h2
    linarith [hcon.2]
  have hsub : {n ∈ Ico A (A + H) | ‖SS4 P n‖ < c / 4} ⊆
      {n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq4 q n‖} ∪
        {n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq4 q n‖} := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    rcases hpt n hn2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn1, h⟩)
  have hc1 := card_le_card hsub
  have hc2 := card_union_le {n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq4 q n‖}
    {n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq4 q n‖}
  have v1 := le_trans (count_le_var (Ico A (A + H)) (fun n => ∑ q ∈ R2, Aq4 q n) (1 / 2)
    (by norm_num)) (var_block4 P Q₂ R2 hR2sub hR2large A H hH)
  have v2 := le_trans (count_le_var (Ico A (A + H)) (fun n => ∑ q ∈ B, Aq4 q n) (c / 4)
    (by positivity)) (var_block4 P k B hBsub hBlarge A H hH)
  have e1 : (#{n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq4 q n‖} : ℝ) ≤
      4 * (H * Tl4 Q₂ P + (P : ℝ) ^ 6 / 2) := by
    unfold Tl4; nlinarith
  have e2 : (#{n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq4 q n‖} : ℝ) ≤
      16 / c ^ 2 * (H * Tl4 k P + (P : ℝ) ^ 6 / 2) := by
    unfold Tl4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have : (#{n ∈ Ico A (A + H) | ‖SS4 P n‖ < c / 4} : ℝ) ≤
      #{n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq4 q n‖} +
        #{n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq4 q n‖} := by
    exact_mod_cast le_trans hc1 hc2
  linarith

end Weyl

#print axioms Weyl.var_block4
#print axioms Weyl.SS4_most_uniform
#print axioms Weyl.tail4_small
