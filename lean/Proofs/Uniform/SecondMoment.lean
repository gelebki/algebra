import Proofs.Uniform.StripCount5
import Mathlib.Algebra.Order.Chebyshev

/-!
# Weighted second-moment counting on an arithmetic progression

Row entries `r < M` with `S = S₀ + 8r`.  For each prime `p` of a pool `P` (`t` distinct odd primes `≤ U`) a set
`R p ⊆ [0,p)` with `L` elements; `Y r = Σ_p p·[S mod p ∈ R p]`.  Then
`ΣY ≥ tL(M − U)`, `ΣY² ≤ C = M·tL[U + (t−1)L] + U²[tL + t(t−1)L²]`, and Cauchy–Schwarz on the support gives
`(tL(M−U))² ≤ C · #{r < M : good r}` whenever every hit certifies `good`.
-/

namespace Tetrahedral

open Finset

lemma sum_ub_periodic (P : ℕ) (hP : 0 < P) (f : ℕ → ℕ) (hf : ∀ x, f (x + P) = f x) (M : ℕ) :
    ∑ i ∈ range M, f i ≤ ((M + P - 1) / P) * ∑ i ∈ range P, f i := by
  have h := sum_block_periodic P f hf 0 ((M + P - 1) / P)
  simp only [zero_add] at h
  rw [← h]
  apply Finset.sum_le_sum_of_subset
  apply Finset.range_mono
  have := Nat.div_add_mod (M + P - 1) P
  have := Nat.mod_lt (M + P - 1) hP
  omega

lemma g_inj (p S0 r r' : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : (S0 + 8 * r) % p = (S0 + 8 * r') % p) :
    r % p = r' % p := by
  have hm : Nat.ModEq p (S0 + 8 * r) (S0 + 8 * r') := h
  have h8 : Nat.ModEq p (8 * r) (8 * r') := Nat.ModEq.add_left_cancel' S0 hm
  have hc : Nat.Coprime p 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.Coprime.pow_right 3 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  exact Nat.ModEq.cancel_left_of_coprime hc h8

lemma period_single (p S0 : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (R : Finset ℕ) (hR : R ⊆ range p) :
    ((range p).filter (fun r => (S0 + 8 * r) % p ∈ R)).card = R.card := by
  have hp0 := hp.pos
  have hinj : Set.InjOn (fun r => (S0 + 8 * r) % p) (range p) := by
    intro r hr r' hr' h
    have := g_inj p S0 r r' hp hp2 h
    rw [Finset.mem_coe, Finset.mem_range] at hr hr'
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at this
  have himg : (range p).image (fun r => (S0 + 8 * r) % p) = range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (Nat.mod_lt _ hp0)
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.card_image_of_injOn (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨r, ⟨_, h⟩, rfl⟩; exact h
  · intro hc
    have : c ∈ (range p).image (fun r => (S0 + 8 * r) % p) := by rw [himg]; exact hR hc
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.mp this
    exact ⟨r, ⟨hr, by rw [hrc]; exact hc⟩, hrc⟩

lemma period_pair (p q S0 : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (Rp Rq : Finset ℕ) :
    ((range (p * q)).filter (fun r => (S0 + 8 * r) % p ∈ Rp ∧ (S0 + 8 * r) % q ∈ Rq)).card ≤ Rp.card * Rq.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun r => ((S0 + 8 * r) % p, (S0 + 8 * r) % q))
  · intro r hr; simp only [Finset.coe_filter, Set.mem_setOf_eq] at hr
    exact Finset.mem_product.mpr ⟨hr.2.1, hr.2.2⟩
  · intro r hr r' hr' h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr hr'
    simp only [Prod.mk.injEq] at h
    have h1 := g_inj p S0 r r' hp hp2 h.1
    have h2 := g_inj q S0 r r' hq hq2 h.2
    have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1, h2⟩
    have e : r % (p * q) = r' % (p * q) := this
    rwa [Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at e

/-- **Second-moment counting lemma.** -/
theorem pool_second_moment (M S0 U L : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U)
    (R : ℕ → Finset ℕ) (hR : ∀ p ∈ P, R p ⊆ range p ∧ (R p).card = L) (good : ℕ → Prop) [DecidablePred good]
    (hgood : ∀ p ∈ P, ∀ r < M, (S0 + 8 * r) % p ∈ R p → good r) (hMU : U ≤ M) :
    (P.card * L * (M - U)) ^ 2 ≤
      (M * (P.card * L) * (U + (P.card - 1) * L) + U ^ 2 * (P.card * L + P.card * (P.card - 1) * L ^ 2)) *
        ((range M).filter good).card := by
  classical
  set t := P.card
  let ind : ℕ → ℕ → ℕ := fun p r => if (S0 + 8 * r) % p ∈ R p then 1 else 0
  let Y : ℕ → ℕ := fun r => ∑ p ∈ P, p * ind p r
  have hind1 : ∀ p r, ind p r ≤ 1 := fun p r => by simp only [ind]; split_ifs <;> omega
  have hindsq : ∀ p r, ind p r * ind p r = ind p r := fun p r => by simp only [ind]; split_ifs <;> simp
  have hper : ∀ p ∈ P, ∀ x, ind p (x + p) = ind p x := by
    intro p _ x; simp only [ind]
    rw [show S0 + 8 * (x + p) = S0 + 8 * x + p * 8 by ring, Nat.add_mul_mod_self_left]
  have hper2 : ∀ p ∈ P, ∀ q ∈ P, ∀ x, ind p (x + p * q) * ind q (x + p * q) = ind p x * ind q x := by
    intro p _ q _ x; simp only [ind]
    have e1 : (S0 + 8 * (x + p * q)) % p = (S0 + 8 * x) % p := by
      rw [show S0 + 8 * (x + p * q) = S0 + 8 * x + p * (8 * q) by ring, Nat.add_mul_mod_self_left]
    have e2 : (S0 + 8 * (x + p * q)) % q = (S0 + 8 * x) % q := by
      rw [show S0 + 8 * (x + p * q) = S0 + 8 * x + q * (8 * p) by ring, Nat.add_mul_mod_self_left]
    rw [e1, e2]
  -- single prime sums
  have hsing : ∀ p ∈ P, (∑ r ∈ range p, ind p r) = L := by
    intro p hp
    obtain ⟨hpp, hp2, _⟩ := hP p hp
    rw [← (hR p hp).2, ← period_single p S0 hpp hp2 (R p) (hR p hp).1, Finset.card_filter]
  have hlow : ∀ p ∈ P, L * (M - U) ≤ p * ∑ r ∈ range M, ind p r := by
    intro p hp
    obtain ⟨hpp, hp2, hpU⟩ := hP p hp
    have h := sum_lb_periodic p (ind p) (hper p hp) 0 M
    simp only [zero_add, hsing p hp] at h
    have h2 : M - U ≤ p * (M / p) := by
      have := Nat.div_add_mod M p; have := Nat.mod_lt M hpp.pos; omega
    calc L * (M - U) ≤ L * (p * (M / p)) := Nat.mul_le_mul_left _ h2
      _ = p * ((M / p) * L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have hdiag : ∀ p ∈ P, p * p * ∑ r ∈ range M, ind p r * ind p r ≤ L * (U * M + U ^ 2) := by
    intro p hp
    obtain ⟨hpp, hp2, hpU⟩ := hP p hp
    simp only [hindsq]
    have h := sum_ub_periodic p hpp.pos (ind p) (hper p hp) M
    rw [hsing p hp] at h
    have h2 : p * ((M + p - 1) / p) ≤ M + U := by
      have := Nat.mul_div_le (M + p - 1) p; have := hpp.pos; omega
    calc p * p * ∑ r ∈ range M, ind p r ≤ p * p * ((M + p - 1) / p * L) := Nat.mul_le_mul_left _ h
      _ = p * L * (p * ((M + p - 1) / p)) := by ring
      _ ≤ U * L * (M + U) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hpU) h2
      _ = L * (U * M + U ^ 2) := by ring
  have hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q * ∑ r ∈ range M, ind p r * ind q r ≤ L ^ 2 * (M + U ^ 2) := by
    intro p hp q hq hpq
    obtain ⟨hpp, hp2, hpU⟩ := hP p hp
    obtain ⟨hqq, hq2, hqU⟩ := hP q hq
    have hpq0 : 0 < p * q := Nat.mul_pos hpp.pos hqq.pos
    have h := sum_ub_periodic (p * q) hpq0 (fun r => ind p r * ind q r) (hper2 p hp q hq) M
    have hper1 : ∑ r ∈ range (p * q), ind p r * ind q r ≤ L * L := by
      have e : ∑ r ∈ range (p * q), ind p r * ind q r =
          ((range (p * q)).filter (fun r => (S0 + 8 * r) % p ∈ R p ∧ (S0 + 8 * r) % q ∈ R q)).card := by
        rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro r _
        simp only [ind]; split_ifs <;> simp_all
      rw [e]
      have := period_pair p q S0 hpp hqq hp2 hq2 hpq (R p) (R q)
      rw [(hR p hp).2, (hR q hq).2] at this; exact this
    have h2 : p * q * ((M + p * q - 1) / (p * q)) ≤ M + p * q := by
      have := Nat.mul_div_le (M + p * q - 1) (p * q); omega
    have h3 : p * q ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul hpU hqU
    calc p * q * ∑ r ∈ range M, ind p r * ind q r
        ≤ p * q * ((M + p * q - 1) / (p * q) * (L * L)) := Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ hper1))
      _ = L ^ 2 * (p * q * ((M + p * q - 1) / (p * q))) := by ring
      _ ≤ L ^ 2 * (M + U ^ 2) := Nat.mul_le_mul_left _ (by omega)
  -- ΣY and ΣY²
  have hsumY : t * (L * (M - U)) ≤ ∑ r ∈ range M, Y r := by
    have e : ∑ r ∈ range M, Y r = ∑ p ∈ P, p * ∑ r ∈ range M, ind p r := by
      simp only [Y]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
    rw [e]
    calc t * (L * (M - U)) = ∑ _p ∈ P, L * (M - U) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have hsumY2 : ∑ r ∈ range M, Y r ^ 2 ≤
      M * (t * L) * (U + (t - 1) * L) + U ^ 2 * (t * L + t * (t - 1) * L ^ 2) := by
    have e : ∑ r ∈ range M, Y r ^ 2 = ∑ p ∈ P, ∑ q ∈ P, p * q * ∑ r ∈ range M, ind p r * ind q r := by
      simp only [Y, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro r _; ring
    rw [e]
    have hrow : ∀ p ∈ P, ∑ q ∈ P, p * q * ∑ r ∈ range M, ind p r * ind q r ≤
        L * (U * M + U ^ 2) + (t - 1) * (L ^ 2 * (M + U ^ 2)) := by
      intro p hp
      rw [← Finset.add_sum_erase P _ hp]
      apply Nat.add_le_add (hdiag p hp)
      calc ∑ q ∈ P.erase p, p * q * ∑ r ∈ range M, ind p r * ind q r
          ≤ ∑ _q ∈ P.erase p, L ^ 2 * (M + U ^ 2) := by
            apply Finset.sum_le_sum; intro q hq
            exact hoff p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm
        _ = (t - 1) * (L ^ 2 * (M + U ^ 2)) := by rw [Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul]
    calc ∑ p ∈ P, ∑ q ∈ P, p * q * ∑ r ∈ range M, ind p r * ind q r
        ≤ ∑ _p ∈ P, (L * (U * M + U ^ 2) + (t - 1) * (L ^ 2 * (M + U ^ 2))) := Finset.sum_le_sum hrow
      _ = t * (L * (U * M + U ^ 2) + (t - 1) * (L ^ 2 * (M + U ^ 2))) := by rw [Finset.sum_const, smul_eq_mul]
      _ = M * (t * L) * (U + (t - 1) * L) + U ^ 2 * (t * L + t * (t - 1) * L ^ 2) := by ring
  -- Cauchy–Schwarz on the support
  set T := (range M).filter (fun r => Y r ≠ 0)
  have hTsum : ∑ r ∈ range M, Y r = ∑ r ∈ T, Y r := by
    rw [Finset.sum_filter_ne_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := Y)
  have hT2 : ∑ r ∈ T, Y r ^ 2 ≤ ∑ r ∈ range M, Y r ^ 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hTg : T.card ≤ ((range M).filter good).card := by
    apply Finset.card_le_card
    intro r hr
    simp only [T, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨hr.1, ?_⟩
    obtain ⟨p, hp, hpY⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr.2
    have : ind p r ≠ 0 := by intro h; apply hpY; rw [h, mul_zero]
    simp only [ind] at this
    split_ifs at this with hh
    · exact hgood p hp r hr.1 hh
    · exact absurd rfl this
  calc (t * L * (M - U)) ^ 2 = (t * (L * (M - U))) ^ 2 := by ring
    _ ≤ (∑ r ∈ range M, Y r) ^ 2 := Nat.pow_le_pow_left hsumY 2
    _ = (∑ r ∈ T, Y r) ^ 2 := by rw [hTsum]
    _ ≤ T.card * ∑ r ∈ T, Y r ^ 2 := hcs
    _ ≤ ((range M).filter good).card * (M * (t * L) * (U + (t - 1) * L) + U ^ 2 * (t * L + t * (t - 1) * L ^ 2)) :=
        Nat.mul_le_mul hTg (hT2.trans hsumY2)
    _ = _ := by ring

end Tetrahedral

#print axioms Tetrahedral.pool_second_moment
