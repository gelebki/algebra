import Proofs.Assembly2

/-! # Assembly, step 3: the mean square of the error term, explicitly -/

namespace Weyl

open Complex Finset

/-- `∑_{(q,a) ∈ Fr P} |S(q,a)|¹⁰ ≤ ∑_{q ≤ P} g(q) ≤ G`. -/
lemma S10_sum (P : ℕ) : ∑ p ∈ Fr P, ‖Scomp p.1 p.2‖ ^ 10 ≤ ∑' q, gq q := by
  refine le_trans ?_ (gq_summable.sum_le_tsum (Ioc 0 P) (fun q _ => gq_nonneg q))
  have hmaps : ∀ p ∈ Fr P, p.1 ∈ Ioc 0 P := by
    intro p hp
    simp only [Fr, mem_filter, mem_product, mem_Icc] at hp
    exact mem_Ioc.mpr ⟨hp.1.1.1, hp.1.1.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := (mem_Ioc.mp hq).1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpt : ∀ p ∈ (Fr P).filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 10 ≤ gq q / q := by
    intro p hp
    simp only [Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
    have hq1 : 1 ≤ p.1 := hp.1.1.1.1
    have hcop : Nat.Coprime p.2 p.1 := hp.1.2.2
    have hpq : p.1 = q := hp.2
    have := S10_bound p.1 hq1 p.2 (Nat.isCoprime_iff_coprime.mpr hcop)
    try simp only [Int.cast_natCast] at this
    rw [hpq] at this ⊢
    rw [le_div_iff₀ hqr]; linarith
  have hcard : ((Fr P).filter (fun p => p.1 = q)).card ≤ q := by
    have hsub : (Fr P).filter (fun p => p.1 = q) ⊆ {q} ×ˢ range q := by
      intro p hp
      simp only [Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp
      have hlt : p.2 < p.1 := hp.1.2.1
      have hpq : p.1 = q := hp.2
      simp only [mem_product, mem_singleton, mem_range]; exact ⟨hpq, hpq ▸ hlt⟩
    calc _ ≤ ({q} ×ˢ range q).card := card_le_card hsub
      _ = q := by simp
  calc ∑ p ∈ (Fr P).filter (fun p => p.1 = q), ‖Scomp p.1 p.2‖ ^ 10
      ≤ ∑ _p ∈ (Fr P).filter (fun p => p.1 = q), gq q / q := sum_le_sum hpt
    _ = ((Fr P).filter (fun p => p.1 = q)).card * (gq q / q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q * (gq q / q) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        exact div_nonneg (gq_nonneg q) hqr.le
    _ = gq q := by field_simp

/-- Divisor counts up to `6912·Q¹⁴⁴` are at most `Q`, for large `Q`. -/
lemma tau_small : ∃ Q1 : ℕ, ∀ Q ≥ Q1, ∀ n, 1 ≤ n → n ≤ 6912 * Q ^ 144 → n.divisors.card ≤ Q := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ n, n ≠ 0 → n.divisors.card ^ 150 ≤ C * n :=
    ⟨_, fun n hn => Divisor.divisor_bound 150 n hn⟩
  refine ⟨6912 * C + 1, fun Q hQ n hn1 hn => ?_⟩
  have h1 := hC n (by omega)
  have hQ1 : 1 ≤ Q := by omega
  have h2 : C * n ≤ Q ^ 150 := by
    calc C * n ≤ C * (6912 * Q ^ 144) := Nat.mul_le_mul_left _ hn
      _ = (6912 * C) * Q ^ 144 := by ring
      _ ≤ Q ^ 6 * Q ^ 144 := by
          apply Nat.mul_le_mul_right
          calc 6912 * C ≤ Q := by omega
            _ ≤ Q ^ 6 := Nat.le_self_pow (by norm_num) Q
      _ = Q ^ 150 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp (le_trans h1 h2)

lemma E_le_sq (n : ℕ) : E n ≤ n.divisors.card ^ 2 := by
  unfold E
  calc _ ≤ (n.divisors ×ˢ n.divisors).card := card_filter_le _ _
    _ = n.divisors.card ^ 2 := by rw [card_product, sq]

lemma mono (q : ℝ) (hq : 1 ≤ q) (a b : ℕ) (h : a ≤ b) : q ^ a ≤ q ^ b :=
  pow_le_pow_right₀ hq h

section
variable (Q : ℕ) (hQ : 10 ≤ Q)
include hQ

lemma logK_le : Real.log (KK Q : ℕ) ≤ 140 * (Q : ℝ) := by
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  set q : ℝ := (Q : ℝ) with hqd
  have hK : ((KK Q : ℕ) : ℝ) = 6912 * q ^ 136 := by unfold KK; push_cast; rfl
  rw [hK]
  have h4 : 6912 ≤ q ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hq 4; norm_num at this; linarith
  have : 6912 * q ^ 136 ≤ q ^ 140 := by
    calc 6912 * q ^ 136 ≤ q ^ 4 * q ^ 136 := by gcongr
      _ = q ^ 140 := by ring
  calc Real.log (6912 * q ^ 136) ≤ Real.log (q ^ 140) := Real.log_le_log (by positivity) this
    _ = 140 * Real.log q := by rw [Real.log_pow]; norm_num
    _ ≤ 140 * q := by have := Real.log_le_self (by linarith : (0 : ℝ) ≤ q); linarith

lemma logX2_le : Real.log (((XX Q : ℕ) : ℝ) ^ 2) ≤ 100 * (Q : ℝ) := by
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  set q : ℝ := (Q : ℝ) with hqd
  have hX : ((XX Q : ℕ) : ℝ) = 12 * q ^ 48 := by unfold XX; push_cast; rfl
  rw [hX]
  have h4 : 144 ≤ q ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hq 4; norm_num at this; linarith
  have : (12 * q ^ 48) ^ 2 ≤ q ^ 100 := by
    calc (12 * q ^ 48) ^ 2 = 144 * q ^ 96 := by ring
      _ ≤ q ^ 4 * q ^ 96 := by gcongr
      _ = q ^ 100 := by ring
  calc Real.log ((12 * q ^ 48) ^ 2) ≤ Real.log (q ^ 100) := Real.log_le_log (by positivity) this
    _ = 100 * Real.log q := by rw [Real.log_pow]; norm_num
    _ ≤ 100 * q := by have := Real.log_le_self (by linarith : (0 : ℝ) ≤ q); linarith

lemma Bminor_le : Bminor (XX Q) (PP Q) (KK Q) Q ≤ (12288 * (Q : ℝ) ^ 93) ^ 2 := by
  have hq : (10 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlK := logK_le Q hQ
  have hlK0 : 0 ≤ Real.log (KK Q : ℕ) := Real.log_nonneg (by
    have : 1 ≤ KK Q := by unfold KK; have := Nat.one_le_pow 136 Q (by omega); omega
    exact_mod_cast this)
  unfold Bminor
  have hX : ((XX Q : ℕ) : ℝ) = 12 * (Q : ℝ) ^ 48 := by unfold XX; push_cast; rfl
  have hP : ((PP Q : ℕ) : ℝ) = (Q : ℝ) ^ 8 := by unfold PP; push_cast; rfl
  have hK : ((KK Q : ℕ) : ℝ) = 6912 * (Q : ℝ) ^ 136 := by unfold KK; push_cast; rfl
  rw [hX, hP]
  rw [hK] at hlK hlK0 ⊢
  set l := Real.log (6912 * (Q : ℝ) ^ 136)
  set q : ℝ := (Q : ℝ) with hqd
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have e1 : 6 * (12 * q ^ 48) ^ 3 / q ^ 8 = 10368 * q ^ 136 := by field_simp; ring
  rw [e1]
  have m1 := mono q hq1 136 137 (by norm_num)
  have m2 := mono q hq1 97 137 (by norm_num)
  have m3 := mono q hq1 48 137 (by norm_num)
  have m4 := mono q hq1 96 138 (by norm_num)
  have hl : 1 + l ≤ 141 * q := by linarith
  have i2 : (12 * q ^ 48) ^ 2 * (1 + l) ≤ 20304 * q ^ 137 := by
    calc (12 * q ^ 48) ^ 2 * (1 + l) ≤ (12 * q ^ 48) ^ 2 * (141 * q) := by gcongr
      _ = 20304 * q ^ 97 := by ring
      _ ≤ 20304 * q ^ 137 := by linarith
  have i4 : 6912 * q ^ 136 * (1 + l) ≤ 974592 * q ^ 137 := by
    calc 6912 * q ^ 136 * (1 + l) ≤ 6912 * q ^ 136 * (141 * q) := by gcongr
      _ = 974592 * q ^ 137 := by ring
  have inner : 10368 * q ^ 136 + (12 * q ^ 48) ^ 2 * (1 + l) + 6 * (12 * q ^ 48) +
      6912 * q ^ 136 * (1 + l) ≤ 1005336 * q ^ 137 := by linarith
  have hD : 4 * q * (10368 * q ^ 136 + (12 * q ^ 48) ^ 2 * (1 + l) + 6 * (12 * q ^ 48) +
      6912 * q ^ 136 * (1 + l)) ≤ 4021344 * q ^ 138 := by
    calc _ ≤ 4 * q * (1005336 * q ^ 137) := by gcongr
      _ = 4021344 * q ^ 138 := by ring
  have hA : (4 * (12 * q ^ 48) + 2) * (12 * q ^ 48) ≤ 864 * q ^ 138 := by
    have : (4 * (12 * q ^ 48) + 2) * (12 * q ^ 48) ≤ 864 * q ^ 96 := by
      have : 2 ≤ 2 * (12 * q ^ 48) := by have := one_le_pow₀ hq1 (n := 48); linarith
      calc (4 * (12 * q ^ 48) + 2) * (12 * q ^ 48) ≤ (4 * (12 * q ^ 48) + 2 * (12 * q ^ 48)) *
            (12 * q ^ 48) := by gcongr
        _ = 864 * q ^ 96 := by ring
    linarith
  have hB : 2 * (12 * q ^ 48) + 1 ≤ 36 * q ^ 48 := by
    have := one_le_pow₀ hq1 (n := 48); linarith
  calc (2 * (12 * q ^ 48) + 1) * ((4 * (12 * q ^ 48) + 2) * (12 * q ^ 48) +
        4 * q * (10368 * q ^ 136 + (12 * q ^ 48) ^ 2 * (1 + l) + 6 * (12 * q ^ 48) +
          6912 * q ^ 136 * (1 + l)))
      ≤ (36 * q ^ 48) * (864 * q ^ 138 + 4021344 * q ^ 138) := by
        apply mul_le_mul hB (by linarith) (by positivity) (by positivity)
    _ = 144799488 * q ^ 186 := by ring
    _ ≤ 150994944 * q ^ 186 := by gcongr; norm_num
    _ = (12288 * q ^ 93) ^ 2 := by ring

end

end Weyl

#print axioms Weyl.Bminor_le
#print axioms Weyl.tau_small
#print axioms Weyl.S10_sum
