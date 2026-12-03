import Proofs.Multiplicative

/-!
# The singular series by denominators: `A_q(n)` is multiplicative

`A_q(n) = ∑_{a < q, gcd(a,q)=1} S(q, a)⁵·e(−an/q)`. For `gcd(6q₁, q₂) = 1`,
`A_{q₁q₂}(n) = A_{q₁}(n)·A_{q₂}(n)` (Chinese remainder theorem on the numerators).
-/

namespace Weyl

open Complex Finset

/-- Reduced residues mod `q`. -/
abbrev U (q : ℕ) : Finset ℕ := (range q).filter (fun a => Nat.Coprime q a)

/-- The denominator-`q` part of the singular series. -/
noncomputable def Aq (q n : ℕ) : ℂ := ∑ a ∈ U q, Scomp q a ^ 5 * e (-((a : ℝ) / q * n))

lemma Scomp_add_mul (q : ℕ) (a t : ℤ) : Scomp q (a + q * t) = Scomp q a := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  unfold Scomp
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show ((a + q * t : ℤ) : ℝ) / q * (Q r : ℝ) = (a : ℝ) / q * (Q r : ℝ) + ((t * Q r : ℤ) : ℝ) by
    push_cast; field_simp, e_add, (e_eq_one_iff _).mpr ⟨_, rfl⟩, mul_one]

lemma Scomp_mod (q a : ℕ) : Scomp q ((a % q : ℕ) : ℤ) = Scomp q (a : ℤ) := by
  have h := Scomp_add_mul q ((a % q : ℕ) : ℤ) ((a / q : ℕ) : ℤ)
  rw [← h]; congr 1; push_cast
  have := Nat.mod_add_div a q
  exact_mod_cast this

lemma e_frac_mod (q a n : ℕ) (hq : 0 < q) :
    e (-((((a % q : ℕ) : ℝ)) / q * n)) = e (-((a : ℝ) / q * n)) := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := Nat.mod_add_div a q
  rw [show -((a : ℝ) / q * n) = -((((a % q : ℕ) : ℝ)) / q * n) +
      ((-(((a / q : ℕ) : ℤ)) * (n : ℤ) : ℤ) : ℝ) by
    have : (a : ℝ) = ((a % q : ℕ) : ℝ) + q * ((a / q : ℕ) : ℝ) := by exact_mod_cast h.symm
    rw [this]; simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; field_simp; ring,
    e_add, (e_eq_one_iff _).mpr ⟨_, rfl⟩, mul_one]

/-- **Multiplicativity.** For `gcd(6q₁, q₂) = 1`: `A_{q₁q₂}(n) = A_{q₁}(n)·A_{q₂}(n)`. -/
theorem Aq_mul (q₁ q₂ n : ℕ) (h1 : 0 < q₁) (h2 : 0 < q₂) (hco : Nat.Coprime (6 * q₁) q₂) :
    Aq (q₁ * q₂) n = Aq q₁ n * Aq q₂ n := by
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
  unfold Aq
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

/-! ### Regrouping reduced fractions by their denominator -/

lemma Fr_regroup (P : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc 1 P) (F : ℕ × ℕ → ℂ) :
    ∑ p ∈ (Fr P).filter (fun p => p.1 ∈ B), F p = ∑ q ∈ B, ∑ a ∈ U q, F (q, a) := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1) (t := B)
    (fun p hp => (mem_filter.mp hp).2)]
  refine sum_congr rfl fun q hq => ?_
  have hqP := mem_Icc.mp (hB hq)
  rw [show ((Fr P).filter (fun p => p.1 ∈ B)).filter (fun p => p.1 = q) =
      (U q).image (fun a => (q, a)) by
    ext ⟨q', a⟩
    simp only [mem_filter, Fr, mem_product, mem_Icc, mem_range, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨⟨⟨_, hlt, hcop⟩, _⟩, hqq⟩ := h
      subst hqq
      exact ⟨a, ⟨hlt, hcop.symm⟩, rfl, rfl⟩
    · intro h
      obtain ⟨a', ⟨hlt, hcop⟩, hqq, haa⟩ := h
      subst hqq; subst haa
      exact ⟨⟨⟨⟨hqP, by omega⟩, hlt, hcop.symm⟩, hq⟩, rfl⟩,
    sum_image (fun a _ b _ h => by simpa using h)]

lemma SS_eq_Aq (P n : ℕ) : SS P n = ∑ q ∈ Icc 1 P, Aq q n := by
  have h := Fr_regroup P (Icc 1 P) subset_rfl (fun p => Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1 * n)))
  rw [show (Fr P).filter (fun p => p.1 ∈ Icc 1 P) = Fr P by
    apply filter_true_of_mem
    intro p hp
    simp only [Fr, mem_filter, mem_product] at hp
    exact hp.1.1] at h
  rw [SS, h]; rfl

lemma LD_eq_Aq (M n : ℕ) (hM : 0 < M) : LD M n = ∑ q ∈ M.divisors, Aq q n := by
  rw [LD_eq_SS M M n hM le_rfl]
  have hsub : M.divisors ⊆ Icc 1 M := by
    intro q hq
    have := Nat.mem_divisors.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos this.1 hM, Nat.le_of_dvd hM this.1⟩
  have h := Fr_regroup M M.divisors hsub (fun p => Scomp p.1 p.2 ^ 5 * e (-((p.2 : ℝ) / p.1 * n)))
  rw [show (Fr M).filter (fun p => p.1 ∈ M.divisors) = (Fr M).filter (fun p => p.1 ∣ M) by
    apply filter_congr
    intro p hp
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
    rw [Nat.mem_divisors]; exact ⟨fun h => h.1, fun h => ⟨h, hM.ne'⟩⟩] at h
  rw [h]; rfl

end Weyl

#print axioms Weyl.Aq_mul
#print axioms Weyl.LD_eq_Aq
