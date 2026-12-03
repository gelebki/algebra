import Proofs.LocalDensity

/-!
# Singular series: the tail has small variance in `n`

Distinct reduced fractions `a/q`, `a'/q'` with `q, q' ≤ P` differ by at least `1/P²` (mod 1), so
over any block of `H` consecutive `n`:

  ∑_n |∑_p c_p e(θ_p n)|² ≤ H·∑|c_p|² + (P²/2)·(∑|c_p|)².
-/

namespace Weyl

open Complex Finset

/-- Distinct reduced fractions are `1/(qq')`-separated: `nd(a/q − a'/q') ≥ 1/(qq')`. -/
lemma Fr_sep (P : ℕ) (p p' : ℕ × ℕ) (hp : p ∈ Fr P) (hp' : p' ∈ Fr P) (hne : p ≠ p') :
    1 / ((p.1 : ℝ) * p'.1) ≤ nd ((p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1) := by
  obtain ⟨q, a⟩ := p
  obtain ⟨q', a'⟩ := p'
  simp only [Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp hp'
  obtain ⟨⟨⟨hq1, -⟩, -⟩, haq, hcop⟩ := hp
  obtain ⟨⟨⟨hq1', -⟩, -⟩, haq', hcop'⟩ := hp'
  simp only
  obtain ⟨j, hj⟩ := nd_eq_abs ((a : ℝ) / q - (a' : ℝ) / q')
  rw [hj]
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  set k : ℤ := (a : ℤ) * q' - (a' : ℤ) * q - j * q * q'
  have hk : (a : ℝ) / q - (a' : ℝ) / q' - j = (k : ℝ) / (q * q') := by
    simp only [k]; push_cast; field_simp
  rw [hk, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q'),
    div_le_div_iff_of_pos_right (by positivity)]
  -- k ≠ 0
  have hk0 : k ≠ 0 := by
    intro h0
    apply hne
    -- a q' − a' q = j q q' and |a q' − a' q| < q q' force j = 0
    have hlt1 : (a : ℤ) * q' < q * q' := mul_lt_mul_of_pos_right (by exact_mod_cast haq) (by omega)
    have hlt2 : (a' : ℤ) * q < q' * q := mul_lt_mul_of_pos_right (by exact_mod_cast haq') (by omega)
    have h0' : (a : ℤ) * q' - (a' : ℤ) * q = j * (q * q') := by simp only [k] at h0; linarith
    have hj0 : j = 0 := by
      by_contra hjne
      have h3 : (q : ℤ) * q' ≤ |j * (q * q')| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < q * q')]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hjne)
      have h4 : |(a : ℤ) * q' - (a' : ℤ) * q| < q * q' := by
        rw [abs_lt]; constructor <;> nlinarith [Nat.zero_le a, Nat.zero_le a']
      rw [← h0'] at h3; linarith
    rw [hj0, zero_mul, sub_eq_zero] at h0'
    have hcross : a * q' = a' * q := by exact_mod_cast h0'
    have hqq : q = q' := by
      have d1 : q ∣ a * q' := ⟨a', by rw [hcross]; ring⟩
      have d2 : q' ∣ a' * q := ⟨a, by rw [← hcross]; ring⟩
      exact Nat.dvd_antisymm ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_left d1)
        ((Nat.Coprime.symm hcop').dvd_of_dvd_mul_left d2)
    subst hqq
    have : a = a' := Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) hcross
    rw [this]
  have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  exact this

/-- `|∑_{n ∈ [A, B]} e(δn)| ≤ 1/(2η)` whenever `nd δ ≥ η > 0`. -/
lemma block_lin (δ η : ℝ) (A B : ℤ) (hη : 0 < η) (h : η ≤ nd δ) :
    ‖∑ n ∈ Icc A B, e (δ * n)‖ ≤ 1 / (2 * η) := by
  refine le_trans (lin_bound δ A B (lt_of_lt_of_le hη h)) ?_
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Near-orthogonality.** For a family of frequencies `θ_p` that are pairwise `η`-separated mod 1:
`∑_{n∈[A,B]} |∑_p c_p e(θ_p n)|² ≤ (B−A+1)·∑|c_p|² + (1/(2η))·(∑|c_p|)²`. -/
theorem large_sieve_easy {ι : Type*} [DecidableEq ι] (G : Finset ι) (c : ι → ℂ) (θ : ι → ℝ)
    (η : ℝ) (hη : 0 < η) (hsep : ∀ p ∈ G, ∀ p' ∈ G, p ≠ p' → η ≤ nd (θ p - θ p')) (A B : ℤ) :
    ∑ n ∈ Icc A B, ‖∑ p ∈ G, c p * e (θ p * n)‖ ^ 2 ≤
      ((Icc A B).card : ℝ) * ∑ p ∈ G, ‖c p‖ ^ 2 + 1 / (2 * η) * (∑ p ∈ G, ‖c p‖) ^ 2 := by
  have hexp : ∀ n : ℤ, ((‖∑ p ∈ G, c p * e (θ p * n)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ G, ∑ p' ∈ G, c p * (starRingEnd ℂ) (c p') * e ((θ p - θ p') * n) := by
    intro n
    rw [norm_sq_eq, map_sum, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
    rw [map_mul, ← e_neg, show (θ p - θ p') * n = θ p * n + -(θ p' * n) by ring, e_add]; ring
  have hreal : ∑ n ∈ Icc A B, ‖∑ p ∈ G, c p * e (θ p * n)‖ ^ 2 =
      (∑ p ∈ G, ∑ p' ∈ G, c p * (starRingEnd ℂ) (c p') *
        ∑ n ∈ Icc A B, e ((θ p - θ p') * n)).re := by
    have : ((∑ n ∈ Icc A B, ‖∑ p ∈ G, c p * e (θ p * n)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ G, ∑ p' ∈ G, c p * (starRingEnd ℂ) (c p') * ∑ n ∈ Icc A B, e ((θ p - θ p') * n) := by
      push_cast
      simp only [← Complex.ofReal_pow, hexp]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun p' _ => ?_
      rw [mul_sum]
    rw [← this, Complex.ofReal_re]
  rw [hreal]
  refine le_trans (Complex.re_le_norm _) ?_
  refine le_trans (norm_sum_le _ _) ?_
  have hpp : ∀ p ∈ G, ‖∑ p' ∈ G, c p * (starRingEnd ℂ) (c p') * ∑ n ∈ Icc A B, e ((θ p - θ p') * n)‖
      ≤ ((Icc A B).card : ℝ) * ‖c p‖ ^ 2 + 1 / (2 * η) * (‖c p‖ * ∑ p' ∈ G, ‖c p'‖) := by
    intro p hp
    rw [← add_sum_erase G _ hp]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [sub_self, norm_mul, norm_mul, Complex.norm_conj]
      have : ‖∑ n ∈ Icc A B, e ((0 : ℝ) * n)‖ ≤ (Icc A B).card := by
        refine le_trans (norm_sum_le _ _) ?_; simp [norm_e]
      nlinarith [norm_nonneg (c p)]
    · refine le_trans (norm_sum_le _ _) ?_
      calc ∑ p' ∈ G.erase p, ‖c p * (starRingEnd ℂ) (c p') * ∑ n ∈ Icc A B, e ((θ p - θ p') * n)‖
          ≤ ∑ p' ∈ G.erase p, ‖c p‖ * ‖c p'‖ * (1 / (2 * η)) := by
            refine sum_le_sum fun p' hp' => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hne : p' ≠ p := (mem_erase.mp hp').1
            have := block_lin (θ p - θ p') η A B hη (hsep p hp p' (mem_erase.mp hp').2 (Ne.symm hne))
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ ∑ p' ∈ G, ‖c p‖ * ‖c p'‖ * (1 / (2 * η)) :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = 1 / (2 * η) * (‖c p‖ * ∑ p' ∈ G, ‖c p'‖) := by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine le_trans (sum_le_sum hpp) (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, sq]

end Weyl

#print axioms Weyl.large_sieve_easy
