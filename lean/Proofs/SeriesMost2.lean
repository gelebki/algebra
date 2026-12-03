import Proofs.LocalLower

/-!
# The singular series is bounded below for most `n` (uniform version)

With `M₁ = (Q₂!)^k`:  `𝔖_P(n) = LD(M₁, n)·Σ₂(n) + Bad(n)`, where
* `LD(M₁, n) ≥ c = 1/(6·m₀⁴)` for every `n` (uniformly in `k`);
* `Σ₂(n) − 1` and `Bad(n)` are sums over denominators `> Q₂`, resp. `> k`, with small variance.

So `|𝔖_P(n)| ≥ c/4` except for few `n`; the exceptional count does not involve `c` through the
tail beyond `Q₂`, which removes the circularity.
-/

namespace Weyl

open Complex Finset

/-- Variance over a block for a sum of `A_q` with all denominators `> Q`. -/
lemma var_block (P Q : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc 1 P) (hQ : ∀ q ∈ B, Q < q)
    (A H : ℕ) (hH : 1 ≤ H) :
    ∑ n ∈ Ico A (A + H), ‖∑ q ∈ B, Aq q n‖ ^ 2 ≤
      H * ∑ q ∈ Ioc Q P, gq q + (P : ℝ) ^ 6 / 2 := by
  have hP : 0 < P ∨ B = ∅ := by
    rcases Nat.eq_zero_or_pos P with h | h
    · right; apply eq_empty_of_forall_notMem; intro q hq
      have := mem_Icc.mp (hB hq); omega
    · left; exact h
  set G := (Fr P).filter (fun p => p.1 ∈ B)
  have hreg : ∀ n : ℕ, ∑ q ∈ B, Aq q n = ∑ p ∈ G, Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1 * n)) := by
    intro n; rw [Fr_regroup P B hB]; rfl
  rcases hP with hP | hB0
  swap
  · subst hB0
    have h0 : (0 : ℝ) ≤ H * ∑ q ∈ Ioc Q P, gq q + (P : ℝ) ^ 6 / 2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun q _ => gq_nonneg q)) (by positivity)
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
  have hls := large_sieve_easy G (fun p => Scomp p.1 p.2 ^ 5) (fun p => -((p.2 : ℝ) / p.1))
    (1 / (P : ℝ) ^ 2) hη0 hsep (A : ℤ) ((A + H - 1 : ℕ) : ℤ)
  have hblock : ∑ n ∈ Ico A (A + H), ‖∑ q ∈ B, Aq q n‖ ^ 2 = ∑ n ∈ Icc (A : ℤ) ((A + H - 1 : ℕ) : ℤ),
      ‖∑ p ∈ G, Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1) * n)‖ ^ 2 := by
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
  have hS1 : ∀ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ≤ 1 := by
    intro p hp
    have hpF := (mem_filter.mp hp).1
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hpF
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_Scomp_le _ hpF.1.1.1 _)
  -- the tail
  have h10 : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ^ 2 ≤ ∑ q ∈ Ioc Q P, gq q := by
    have : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ^ 2 = ∑ p ∈ G, ‖Scomp p.1 p.2‖ ^ 10 := by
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
    have hpt : ∀ p ∈ G.filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 10 ≤ gq q / q := by
      intro p hp
      simp only [G, Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
      have hq1 : 1 ≤ p.1 := hp.1.1.1.1.1
      have hcop : Nat.Coprime p.2 p.1 := hp.1.1.2.2
      have hpq : p.1 = q := hp.2
      have := S10_bound p.1 hq1 p.2 (Nat.isCoprime_iff_coprime.mpr hcop)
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
  have hsum1 : ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ≤ (P : ℝ) ^ 2 := by
    calc ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ≤ ∑ _p ∈ G, (1 : ℝ) := sum_le_sum hS1
      _ = G.card := by simp
      _ ≤ (Fr P).card := by exact_mod_cast card_filter_le _ _
      _ ≤ (P : ℝ) ^ 2 := by exact_mod_cast Fr_card P
  have hsum0 : 0 ≤ ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hsq : (∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖) ^ 2 ≤ ((P : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hsum0 hsum1 2
  calc (H : ℝ) * ∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖ ^ 2 + 1 / (2 * (1 / (P : ℝ) ^ 2)) *
        (∑ p ∈ G, ‖Scomp p.1 p.2 ^ 5‖) ^ 2
      ≤ H * ∑ q ∈ Ioc Q P, gq q + 1 / (2 * (1 / (P : ℝ) ^ 2)) * ((P : ℝ) ^ 2) ^ 2 := by
        gcongr
    _ = H * ∑ q ∈ Ioc Q P, gq q + (P : ℝ) ^ 6 / 2 := by field_simp

/-- Counting from a second moment. -/
lemma count_le_var (S : Finset ℕ) (f : ℕ → ℂ) (T : ℝ) (hT : 0 < T) :
    (#{n ∈ S | T < ‖f n‖} : ℝ) * T ^ 2 ≤ ∑ n ∈ S, ‖f n‖ ^ 2 := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
  refine sum_le_sum fun n _ => ?_
  split_ifs with h
  · simp only [Nat.cast_one, one_mul]; exact pow_le_pow_left₀ hT.le h.le 2
  · positivity

/-- The product of the primes in `[5, Q]`. -/
def m0 (Q : ℕ) : ℕ := ∏ p ∈ (Icc 5 Q).filter Nat.Prime, p

lemma m0_pos (Q : ℕ) : 0 < m0 Q :=
  prod_pos fun p hp => (mem_filter.mp hp).2.pos

lemma m0_cop (Q : ℕ) : Nat.Coprime (m0 Q) 6 := by
  apply Nat.Coprime.prod_left
  intro p hp
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  have h5 := (mem_Icc.mp h1).1
  rw [Nat.Prime.coprime_iff_not_dvd h2]
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases p
  · norm_num at hd
  · norm_num at h2

lemma m0_dvd (Q k : ℕ) (hk : 0 < k) : m0 Q ∣ Q.factorial ^ k := by
  refine dvd_trans ?_ (dvd_pow_self _ hk.ne')
  apply Finset.prod_primes_dvd
  · intro p hp; exact (mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact Nat.dvd_factorial h2.pos (mem_Icc.mp h1).2

lemma m0_primes (Q k p : ℕ) (hp : p.Prime) (hd : p ∣ Q.factorial ^ k) (h5 : 5 ≤ p) : p ∣ m0 Q := by
  have h1 : p ∣ Q.factorial := hp.dvd_of_dvd_pow hd
  have h2 : p ≤ Q := (Nat.Prime.dvd_factorial hp).mp h1
  exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, h2⟩, hp⟩)

/-- Denominators coprime to `(Q!)^k`, other than `1`, exceed `Q`. -/
lemma rough_large (Q k q : ℕ) (hk : 0 < k) (hq : 2 ≤ q) (hc : Nat.Coprime q (Q.factorial ^ k)) : Q < q := by
  by_contra h
  push Not at h
  have hp := Nat.minFac_prime (show q ≠ 1 by omega)
  have hpq : q.minFac ∣ q := Nat.minFac_dvd q
  have hpQ : q.minFac ≤ Q := le_trans (Nat.minFac_le (by omega)) h
  have h1 : q.minFac ∣ Q.factorial ^ k :=
    dvd_trans (Nat.dvd_factorial hp.pos hpQ) (dvd_pow_self _ hk.ne')
  have := Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hpq h1 : q.minFac ∣ 1)
  exact hp.one_lt.ne' this

lemma Aq_one (n : ℕ) : Aq 1 n = 1 := by
  unfold Aq U Scomp
  simp [e]

/-- The tail `∑_{Q < q ≤ P} g(q)`. -/
noncomputable def Tl (Q P : ℕ) : ℝ := ∑ q ∈ Ioc Q P, gq q

set_option maxHeartbeats 1000000 in
/-- **The singular series is `≥ c/4` for most `n`**, with `c = 1/(6 m₀⁴)`, `m₀ = ∏_{5≤p≤Q₂} p`,
`M₁ = (Q₂!)^k`. The exceptional count in a block of length `H` is controlled by the tails beyond
`Q₂` (with constant `4`) and beyond `k` (with constant `16/c²`). -/
theorem SS_most_uniform (P Q₂ k A H : ℕ) (hQ : 3 ≤ Q₂) (hk : 0 < k) (hH : 1 ≤ H)
    (hkP : k ≤ P / Q₂.factorial ^ k) :
    (#{n ∈ Ico A (A + H) | ‖SS P n‖ < 1 / (6 * (m0 Q₂ : ℝ) ^ 4) / 4} : ℝ) ≤
      4 * (H * Tl Q₂ P + (P : ℝ) ^ 6 / 2) +
      16 / (1 / (6 * (m0 Q₂ : ℝ) ^ 4)) ^ 2 * (H * Tl k P + (P : ℝ) ^ 6 / 2) := by
  set c : ℝ := 1 / (6 * (m0 Q₂ : ℝ) ^ 4) with hc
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
  have hsplit : ∀ n, ∑ q ∈ Rough P M₁, Aq q n = 1 + ∑ q ∈ R2, Aq q n := by
    intro n; rw [← add_sum_erase _ _ h1R, Aq_one]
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
  -- pointwise: small SS forces a large rough part or a large bad part
  have hpt : ∀ n, ‖SS P n‖ < c / 4 →
      (1 / 2 < ‖∑ q ∈ R2, Aq q n‖) ∨ (c / 4 < ‖∑ q ∈ B, Aq q n‖) := by
    intro n hn
    by_contra hcon
    push Not at hcon
    have hLD : c ≤ ‖LD M₁ n‖ := le_trans
      (LD_lower_uniform M₁ (m0 Q₂) n hM (m0_pos _) (m0_cop _) (m0_dvd _ _ hk)
        (fun p hp hd h5 => m0_primes Q₂ k p hp hd h5))
      (Complex.re_le_norm _)
    have hT : 1 / 2 ≤ ‖1 + ∑ q ∈ R2, Aq q n‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(∑ q ∈ R2, Aq q n))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this; linarith [hcon.1]
    have hfac := SS_factor P M₁ n hM h6
    rw [hsplit] at hfac
    have : c / 2 ≤ ‖LD M₁ n * (1 + ∑ q ∈ R2, Aq q n)‖ := by
      rw [norm_mul]
      calc c / 2 = c * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul hLD hT (by norm_num) (norm_nonneg _)
    have h2 := norm_sub_norm_le (LD M₁ n * (1 + ∑ q ∈ R2, Aq q n)) (-(∑ q ∈ B, Aq q n))
    rw [sub_neg_eq_add, norm_neg, ← hfac] at h2
    linarith [hcon.2]
  have hsub : {n ∈ Ico A (A + H) | ‖SS P n‖ < c / 4} ⊆
      {n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq q n‖} ∪
        {n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq q n‖} := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    rcases hpt n hn2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn1, h⟩)
  have hc1 := card_le_card hsub
  have hc2 := card_union_le {n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq q n‖}
    {n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq q n‖}
  have v1 := le_trans (count_le_var (Ico A (A + H)) (fun n => ∑ q ∈ R2, Aq q n) (1 / 2)
    (by norm_num)) (var_block P Q₂ R2 hR2sub hR2large A H hH)
  have v2 := le_trans (count_le_var (Ico A (A + H)) (fun n => ∑ q ∈ B, Aq q n) (c / 4)
    (by positivity)) (var_block P k B hBsub hBlarge A H hH)
  have e1 : (#{n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq q n‖} : ℝ) ≤
      4 * (H * Tl Q₂ P + (P : ℝ) ^ 6 / 2) := by
    unfold Tl; nlinarith
  have e2 : (#{n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq q n‖} : ℝ) ≤
      16 / c ^ 2 * (H * Tl k P + (P : ℝ) ^ 6 / 2) := by
    unfold Tl
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have : (#{n ∈ Ico A (A + H) | ‖SS P n‖ < c / 4} : ℝ) ≤
      #{n ∈ Ico A (A + H) | 1 / 2 < ‖∑ q ∈ R2, Aq q n‖} +
        #{n ∈ Ico A (A + H) | c / 4 < ‖∑ q ∈ B, Aq q n‖} := by
    exact_mod_cast le_trans hc1 hc2
  linarith

end Weyl

#print axioms Weyl.var_block
#print axioms Weyl.SS_most_uniform
