import Proofs.Transition

/-!
# Major arcs: bookkeeping

Fix `P` (largest denominator), `L` (Fejér half-width) and `N` with every `q ≤ P` dividing `N`.
The arcs are indexed by reduced fractions `a/q` with `1 ≤ q ≤ P`, `0 ≤ a < q`, and an offset
`|m| < L`; the corresponding frequency is `ι(q, a, m) = a·(N/q) + m  (mod N)`.

* **Disjointness:** if `2·L·P² < N`, different `(q, a, m)` give different frequencies.
* **Coverage:** every frequency `j` within `1/(qK)` of some `a/q` with `q ≤ P` (the major set
  `Maj`) is an `ι(q, a, m)`, as soon as `N/K < L`.
-/

namespace Weyl

open Complex Finset

/-- Reduced fractions `a/q` with `1 ≤ q ≤ P`, `0 ≤ a < q`. -/
def Fr (P : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 P ×ˢ range P).filter fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1

/-- The frequency of `(q, a, m)`: `a·(N/q) + m mod N`. -/
def ι (N : ℕ) (q a : ℕ) (m : ℤ) : ℕ := (((a * (N / q) : ℕ) : ℤ) + m) % (N : ℤ) |>.toNat

lemma ι_lt (N q a : ℕ) (m : ℤ) (hN : 0 < N) : ι N q a m < N := by
  unfold ι
  have := Int.emod_lt_of_pos ((((a * (N / q) : ℕ) : ℤ) + m)) (show (0 : ℤ) < N by omega)
  have := Int.emod_nonneg ((((a * (N / q) : ℕ) : ℤ) + m)) (show (N : ℤ) ≠ 0 by omega)
  omega

lemma ι_cast (N q a : ℕ) (m : ℤ) (hN : 0 < N) :
    (ι N q a m : ℤ) = (((a * (N / q) : ℕ) : ℤ) + m) % (N : ℤ) := by
  unfold ι
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- **Disjointness of the arcs.** -/
theorem ι_inj (N P L : ℕ) (hN : 0 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N)
    (hsep : 2 * L * P ^ 2 < N) (p p' : ℕ × ℕ) (hp : p ∈ Fr P) (hp' : p' ∈ Fr P)
    (m m' : ℤ) (hm : |m| < L) (hm' : |m'| < L) (h : ι N p.1 p.2 m = ι N p'.1 p'.2 m') :
    p = p' ∧ m = m' := by
  obtain ⟨q, a⟩ := p
  obtain ⟨q', a'⟩ := p'
  simp only [Fr, mem_filter, mem_product, mem_Icc, mem_range] at hp hp'
  obtain ⟨⟨⟨hq1, hqP⟩, -⟩, haq, hcop⟩ := hp
  obtain ⟨⟨⟨hq1', hqP'⟩, -⟩, haq', hcop'⟩ := hp'
  have h1 := ι_cast N q a m hN
  have h2 := ι_cast N q' a' m' hN
  have hmod : (((a * (N / q) : ℕ) : ℤ) + m) % N = (((a' * (N / q') : ℕ) : ℤ) + m') % N := by
    rw [← h1, ← h2, h]
  have hdvd := Int.ModEq.dvd hmod.symm
  obtain ⟨t, ht⟩ := hdvd
  -- multiply through by q·q'
  obtain ⟨u, hu⟩ := hdiv q hq1 hqP
  obtain ⟨u', hu'⟩ := hdiv q' hq1' hqP'
  have hNq : N / q = u := by rw [hu, Nat.mul_div_cancel_left _ (by omega)]
  have hNq' : N / q' = u' := by rw [hu', Nat.mul_div_cancel_left _ (by omega)]
  rw [hNq, hNq'] at ht
  push_cast at ht
  have hNz : (N : ℤ) = q * u := by exact_mod_cast hu
  have hNz' : (N : ℤ) = q' * u' := by exact_mod_cast hu'
  -- q q' (m' - m) = N (q q' t − a' q + a q')  … rearranged
  have key : (q : ℤ) * q' * (m - m') = N * ((a' : ℤ) * q - (a : ℤ) * q' + q * q' * t) := by
    have e1 : (q : ℤ) * q' * (a * u) = N * (a * q') := by rw [hNz]; ring
    have e2 : (q : ℤ) * q' * (a' * u') = N * (a' * q) := by rw [hNz']; ring
    linear_combination ((q : ℤ) * q') * ht - e1 + e2
  have hqpos : (0 : ℤ) < q * q' := by positivity
  have hq : (q : ℤ) * q' ≤ P ^ 2 := by
    have : q * q' ≤ P ^ 2 := by rw [sq]; exact Nat.mul_le_mul hqP hqP'
    exact_mod_cast this
  have hP1 : (1 : ℤ) ≤ P ^ 2 := by
    have : 1 ≤ P := le_trans hq1 hqP
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ this
    exact_mod_cast this
  have hbound : |(q : ℤ) * q' * (m - m')| < N := by
    rw [abs_mul, abs_of_pos hqpos]
    have hd : |m - m'| < 2 * L := by
      have := abs_sub m m'
      linarith
    have hs : ((2 * L * P ^ 2 : ℕ) : ℤ) < N := by exact_mod_cast hsep
    push_cast at hs
    calc (q : ℤ) * q' * |m - m'| ≤ P ^ 2 * |m - m'| :=
          mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      _ < P ^ 2 * (2 * L) := mul_lt_mul_of_pos_left hd (by linarith)
      _ = 2 * L * P ^ 2 := by ring
      _ < N := hs
  have hzero : (a' : ℤ) * q - (a : ℤ) * q' + q * q' * t = 0 := by
    rw [key] at hbound
    by_contra hne
    have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
    have h1' : 1 ≤ |(a' : ℤ) * q - (a : ℤ) * q' + q * q' * t| := Int.one_le_abs hne
    have : (N : ℤ) ≤ |(N : ℤ) * ((a' : ℤ) * q - (a : ℤ) * q' + q * q' * t)| := by
      rw [abs_mul, abs_of_pos hNpos]
      exact le_mul_of_one_le_right hNpos.le h1'
    linarith
  have hmm : m = m' := by
    rw [hzero, mul_zero] at key
    rcases mul_eq_zero.mp key with h | h
    · exfalso; linarith
    · linarith
  -- t = 0 since |a' q − a q'| < q q'
  have ht0 : t = 0 := by
    by_contra hne
    have h3 : (q : ℤ) * q' ≤ |q * q' * t| := by
      rw [abs_mul, abs_of_pos hqpos]
      exact le_mul_of_one_le_right hqpos.le (Int.one_le_abs hne)
    have ha1 : (a : ℤ) * q' < q * q' :=
      mul_lt_mul_of_pos_right (by exact_mod_cast haq) (by positivity)
    have ha2 : (a' : ℤ) * q < q' * q :=
      mul_lt_mul_of_pos_right (by exact_mod_cast haq') (by positivity)
    have ha3 : (0 : ℤ) ≤ a * q' := by positivity
    have ha4 : (0 : ℤ) ≤ a' * q := by positivity
    have h4 : |(a' : ℤ) * q - a * q'| < q * q' := by
      rw [abs_lt]; constructor <;> nlinarith
    have : (q : ℤ) * q' * t = -((a' : ℤ) * q - a * q') := by linarith
    rw [this, abs_neg] at h3
    linarith
  rw [ht0, mul_zero, add_zero] at hzero
  have hcross : a' * q = a * q' := by
    have : (a' : ℤ) * q = a * q' := by linarith
    exact_mod_cast this
  -- reduced fractions with equal cross products are equal
  have hqq : q = q' := by
    have d1 : q ∣ a * q' := ⟨a', by rw [← hcross]; ring⟩
    have d2 : q' ∣ a' * q := ⟨a, by rw [hcross]; ring⟩
    have e1 : q ∣ q' := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left d1
    have e2 : q' ∣ q := (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left d2
    exact Nat.dvd_antisymm e1 e2
  subst hqq
  have : a = a' := by
    have := Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) hcross
    exact this.symm
  subst this
  exact ⟨rfl, hmm⟩

/-- **Coverage.** Every major frequency `j ∈ Maj N P K` is `ι(q, a, m)` for a reduced `a/q`,
`q ≤ P`, and `|m| < L`, once `N/K < L`. -/
theorem cover_maj (N P K L : ℕ) (hN : 0 < N) (hdiv : ∀ q, 1 ≤ q → q ≤ P → q ∣ N)
    (hKL : (N : ℝ) / K < L) (j : ℕ) (hj : j ∈ Maj N P K) :
    ∃ p ∈ Fr P, ∃ m : ℤ, |m| < L ∧ ι N p.1 p.2 m = j := by
  classical
  simp only [Maj, mem_filter, mem_range] at hj
  obtain ⟨hjN, q, hq1, hqP, a, ha⟩ := hj
  set r : ℚ := (a : ℚ) / q
  set d := r.den
  set n₀ := r.num
  have hd0 : 0 < d := r.den_pos
  have hdq : d ∣ q := by
    have := Rat.den_dvd a q
    rw [Rat.divInt_eq_div] at this
    exact_mod_cast Int.natCast_dvd_natCast.mp (by simpa [r, d] using this)
  have hdle : d ≤ q := Nat.le_of_dvd (by omega) hdq
  have hdN : d ∣ N := hdiv d hd0 (le_trans hdle hqP)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  -- a/q = n₀/d
  have hfrac : (a : ℝ) / q = (n₀ : ℝ) / d := by
    have h := Rat.num_div_den r
    have : ((r : ℚ) : ℝ) = (a : ℝ) / q := by simp [r]
    rw [← this, ← h]; push_cast; rfl
  set a₂ : ℕ := (n₀ % (d : ℤ)).toNat
  set t : ℤ := n₀ / d
  have hmod0 : 0 ≤ n₀ % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have hmodlt : n₀ % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have ha₂ : (a₂ : ℤ) = n₀ % d := Int.toNat_of_nonneg hmod0
  have hn₀ : n₀ = d * t + a₂ := by rw [ha₂]; exact (Int.mul_ediv_add_emod n₀ d).symm
  set m : ℤ := (j : ℤ) - ((a₂ * (N / d) : ℕ) : ℤ) - t * N
  have hNd : ((N / d : ℕ) : ℝ) = (N : ℝ) / d := by
    rw [Nat.cast_div hdN (by exact_mod_cast hd0.ne')]
  have hmr : (m : ℝ) = N * ((j : ℝ) / N - (a : ℝ) / q) := by
    rw [hfrac]
    have : (n₀ : ℝ) = d * t + a₂ := by exact_mod_cast hn₀
    have hNd' : (((a₂ * (N / d) : ℕ) : ℤ) : ℝ) = a₂ * ((N : ℝ) / d) := by
      rw [Int.cast_natCast, Nat.cast_mul, hNd]
    have hm' : (m : ℝ) = (j : ℝ) - a₂ * ((N : ℝ) / d) - (t : ℝ) * N := by
      simp only [m]; rw [Int.cast_sub, Int.cast_sub, hNd', Int.cast_mul]; simp
    rw [hm', this]; field_simp; ring
  refine ⟨(d, a₂), ?_, m, ?_, ?_⟩
  · simp only [Fr, mem_filter, mem_product, mem_Icc, mem_range]
    have ha₂d : a₂ < d := by omega
    refine ⟨⟨⟨hd0, le_trans hdle hqP⟩, by omega⟩, ha₂d, ?_⟩
    have hg := Int.gcd_emod n₀ d
    have hred := r.reduced
    rw [Nat.Coprime, ← hred]
    have : Int.gcd (n₀ % d) d = Nat.gcd a₂ d := by
      rw [Int.gcd, ← ha₂]; simp
    rw [← this, hg, Int.gcd]; simp [n₀, d]
  · have hm : |(m : ℝ)| ≤ N / K := by
      rw [hmr, abs_mul, abs_of_pos hNr]
      calc (N : ℝ) * |(j : ℝ) / N - (a : ℝ) / q| ≤ N * (1 / (q * K)) :=
            mul_le_mul_of_nonneg_left ha hNr.le
        _ ≤ N / K := by
            rcases Nat.eq_zero_or_pos K with hK | hK
            · subst hK; simp
            · have hKr : (0 : ℝ) < K := by exact_mod_cast hK
              rw [mul_one_div]
              have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
              exact div_le_div_of_nonneg_left hNr.le hKr (by nlinarith)
    have : |(m : ℝ)| < L := lt_of_le_of_lt hm hKL
    exact_mod_cast this
  · unfold ι
    have : ((a₂ * (N / d) : ℕ) : ℤ) + m = (j : ℤ) + (-t) * N := by simp only [m]; ring
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    simp

end Weyl

#print axioms Weyl.cover_maj

#print axioms Weyl.ι_inj
