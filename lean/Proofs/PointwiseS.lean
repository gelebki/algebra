import Proofs.StationaryPhase

/-!
# A pointwise Hua/Mordell-strength bound for the complete sums

For `q ≥ 1`, `gcd(a, q) = 1`, with `ω(q)` the number of prime factors of `q`:

* `q·‖S(q, a)‖³ ≤ 4·(2^{ω(q)})³`;
* `q·‖S(q, a)‖⁴ ≤ 8·(2^{ω(q)})⁴·q^{-1/3} ≤ 8·τ(q)⁴·q^{-1/3}`.

Ingredients: Mordell (`p`), stationary phase (`p^k`, `k ≥ 2`), multiplicativity (`Scomp_mul`) for
the part coprime to `6`, and vanishing for `3 ∣ q` or `8 ∣ q` (so the `{2,3}`-part is `≤ 4`).
-/

namespace Weyl

open Complex Finset

/-- `ω(q)`: the number of distinct prime factors. -/
abbrev omega (q : ℕ) : ℕ := q.primeFactors.card

lemma omega_mul {m n : ℕ} (h : Nat.Coprime m n) : omega (m * n) = omega m + omega n := by
  unfold omega
  rw [Nat.Coprime.primeFactors_mul h, card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h)]

lemma two_pow_omega_le (n : ℕ) (hn : n ≠ 0) : 2 ^ omega n ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, omega, ← prod_const]
  apply prod_le_prod
  intro p hp
  have : 1 ≤ n.factorization p := by
    have := Nat.prime_of_mem_primeFactors hp
    exact (this.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Prime powers coprime to `6`: `p^k·‖S(p^k, a)‖³ ≤ 8`. -/
lemma S3_prime_pow (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hk : 1 ≤ k) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : ((p ^ k : ℕ) : ℝ) * ‖Scomp (p ^ k) a‖ ^ 3 ≤ 8 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set x := ‖Scomp (p ^ k) a‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1' : k = 1 := by omega
    subst hk1'
    have : Fact p.Prime := ⟨hp⟩
    have h6 := Mordell.Scomp_prime p h5 a ha
    rw [pow_one] at hx ⊢
    rw [← hx] at h6
    have hsq : ((p : ℝ) * x ^ 3) ^ 2 ≤ 36 := by
      have : ((p : ℝ) * x ^ 3) ^ 2 = (p : ℝ) ^ 2 * x ^ 6 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have : 0 ≤ (p : ℝ) * x ^ 3 := by positivity
    nlinarith
  · have h := Scomp_prime_pow p k hp h5 hk2 a ha
    rw [← hx] at h
    have h3 : (x * (p : ℝ) ^ (k / 2)) ^ 3 ≤ 2 ^ 3 :=
      pow_le_pow_left₀ (by positivity) h 3
    have hpk : (p : ℝ) ^ k ≤ (p : ℝ) ^ (3 * (k / 2)) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
    have e3 : (x * (p : ℝ) ^ (k / 2)) ^ 3 = (p : ℝ) ^ (3 * (k / 2)) * x ^ 3 := by ring
    push_cast
    calc (p : ℝ) ^ k * x ^ 3 ≤ (p : ℝ) ^ (3 * (k / 2)) * x ^ 3 :=
          mul_le_mul_of_nonneg_right hpk (by positivity)
      _ ≤ 8 := by rw [← e3]; linarith

/-- Multiplicativity of the cube bound. -/
lemma S3_split (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hco : Nat.Coprime (6 * m) n) (Bm Bn : ℝ)
    (hBm : ∀ a : ℤ, IsCoprime a (m : ℤ) → (m : ℝ) * ‖Scomp m a‖ ^ 3 ≤ Bm)
    (hBn : ∀ a : ℤ, IsCoprime a (n : ℤ) → (n : ℝ) * ‖Scomp n a‖ ^ 3 ≤ Bn)
    (a : ℤ) (ha : IsCoprime a ((m * n : ℕ) : ℤ)) :
    ((m * n : ℕ) : ℝ) * ‖Scomp (m * n) a‖ ^ 3 ≤ Bm * Bn := by
  have hc : Nat.Coprime m n := Nat.Coprime.coprime_dvd_left (dvd_mul_left m 6) hco
  obtain ⟨u, v, huv⟩ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have ha' : a = (a * v) * n + (a * u) * m := by linear_combination (-a) * huv
  push_cast at ha
  have ham : IsCoprime a (m : ℤ) := ha.of_mul_right_left
  have han : IsCoprime a (n : ℤ) := ha.of_mul_right_right
  have hvm : IsCoprime v (m : ℤ) := ⟨n, u, by linear_combination huv⟩
  have hun : IsCoprime u (n : ℤ) := ⟨m, v, by linear_combination huv⟩
  have h1 := hBm (a * v) (ham.mul_left hvm)
  have h2 := hBn (a * u) (han.mul_left hun)
  rw [ha', Scomp_mul m n hm hn hco, norm_mul, mul_pow]
  push_cast
  calc (m : ℝ) * n * (‖Scomp m (a * v)‖ ^ 3 * ‖Scomp n (a * u)‖ ^ 3)
      = ((m : ℝ) * ‖Scomp m (a * v)‖ ^ 3) * ((n : ℝ) * ‖Scomp n (a * u)‖ ^ 3) := by ring
    _ ≤ Bm * Bn := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

/-- For `q` coprime to `6`: `q·‖S(q, a)‖³ ≤ 8^{ω(q)}`. -/
lemma S3_cop6 : ∀ q : ℕ, Nat.Coprime q 6 → ∀ a : ℤ, IsCoprime a (q : ℤ) →
    (q : ℝ) * ‖Scomp q a‖ ^ 3 ≤ 8 ^ omega q := by
  intro q
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro h6 a ha
    have hp6 : Nat.Coprime p 6 := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') h6
    have h5 : 5 ≤ p := by
      by_contra hlt
      push Not at hlt
      have := hp.two_le
      interval_cases p <;> revert hp hp6 <;> decide
    rw [omega, Nat.primeFactors_prime_pow hk.ne' hp, card_singleton, pow_one]
    refine S3_prime_pow p k hp h5 hk a fun hd => ?_
    have hu := ha.isUnit_of_dvd' hd (by push_cast; exact dvd_pow_self _ hk.ne')
    rw [Int.isUnit_iff] at hu
    have := hp.two_le
    rcases hu with h | h <;> omega
  | zero => intro h; norm_num at h
  | one =>
    intro _ a _
    have := norm_Scomp_le 1 one_pos a
    simp only [Nat.cast_one, one_mul, omega, Nat.primeFactors_one, card_empty, pow_zero]
    exact pow_le_one₀ (norm_nonneg _) this
  | coprime m n hm hn hmn ihm ihn =>
    intro h6 a ha
    have hm6 : Nat.Coprime m 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right m n) h6
    have hn6 : Nat.Coprime n 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left n m) h6
    have hco : Nat.Coprime (6 * m) n := Nat.coprime_mul_iff_left.mpr ⟨hn6.symm, hmn⟩
    rw [omega_mul hmn, pow_add]
    exact S3_split m n (by omega) (by omega) hco _ _ (ihm hm6) (ihn hn6) a ha

/-- A divisor of `6^N` divisible by neither `3` nor `8` is at most `4`. -/
lemma le_four_of_dvd_six_pow (d N : ℕ) (hd : d ∣ 6 ^ N) (h3 : ¬ 3 ∣ d) (h8 : ¬ 8 ∣ d) : d ≤ 4 := by
  have hc : Nat.Coprime d (3 ^ N) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_three).mpr h3)))
  have h2 : d ∣ 2 ^ N := by
    rw [show 6 ^ N = 2 ^ N * 3 ^ N by rw [← mul_pow]; norm_num] at hd
    exact hc.dvd_of_dvd_mul_right hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  by_contra hlt
  apply h8
  have : 3 ≤ i := by
    by_contra hi3
    interval_cases i <;> simp_all
  exact ⟨2 ^ (i - 3), by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (i - 3) = i by omega]⟩

/-- **Pointwise cube bound.** For all `q ≥ 1`, `gcd(a, q) = 1`:
`q·‖S(q, a)‖³ ≤ 4·(2^{ω(q)})³`. -/
theorem Scomp_cube_bound (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    (q : ℝ) * ‖Scomp q a‖ ^ 3 ≤ 4 * ((2 : ℝ) ^ omega q) ^ 3 := by
  by_cases hv : 3 ∣ q ∨ 8 ∣ q
  · have h0 : Scomp q a = 0 := by
      rcases hv with h | h
      · exact Scomp_eq_zero_of_three_dvd q a hcop h
      · exact Scomp_eq_zero_of_eight_dvd q a hcop h
    rw [h0, norm_zero]; norm_num
  push Not at hv
  set q₁ := Nat.gcd q (6 ^ q)
  set q₂ := q / q₁
  have hg : q₁ ∣ q := Nat.gcd_dvd_left _ _
  have hq12 : q₁ * q₂ = q := Nat.mul_div_cancel' hg
  have hq1 : 0 < q₁ := Nat.gcd_pos_of_pos_left _ hq
  have hq2 : 0 < q₂ := Nat.div_pos (Nat.le_of_dvd hq hg) hq1
  have h2 : Nat.Coprime q₂ 6 := split_coprime q 6 hq (by norm_num)
  have hco : Nat.Coprime (6 * q₁) q₂ := by
    have hd : 6 * q₁ ∣ 6 ^ (q + 1) := by
      rw [pow_succ']; exact Nat.mul_dvd_mul_left 6 (Nat.gcd_dvd_right _ _)
    exact Nat.Coprime.coprime_dvd_left hd (Nat.Coprime.pow_left _ h2.symm)
  have hq1le : q₁ ≤ 4 := le_four_of_dvd_six_pow q₁ q (Nat.gcd_dvd_right _ _)
    (fun h => hv.1 (dvd_trans h hg)) (fun h => hv.2 (dvd_trans h hg))
  have key := S3_split q₁ q₂ hq1 hq2 hco 4 (8 ^ omega q₂)
    (fun b _ => by
      have := norm_Scomp_le q₁ hq1 b
      have h1 : ‖Scomp q₁ b‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) this
      have h4 : (q₁ : ℝ) ≤ 4 := by exact_mod_cast hq1le
      nlinarith [norm_nonneg (Scomp q₁ b), pow_nonneg (norm_nonneg (Scomp q₁ b)) 3])
    (S3_cop6 q₂ h2) a (by rw [hq12]; exact hcop)
  rw [hq12] at key
  refine le_trans key ?_
  have hom : omega q₂ ≤ omega q :=
    card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg) hq.ne')
  rw [← pow_mul, mul_comm (omega q) 3, pow_mul]
  norm_num
  exact pow_le_pow_right₀ (by norm_num) hom

/-- **Pointwise fourth-power bound (GOAL).** For all `q ≥ 1`, `gcd(a, q) = 1`:
`q·‖S(q, a)‖⁴ ≤ 8·(2^{ω(q)})⁴·q^{-1/3}`. -/
theorem Scomp_pointwise_omega (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    (q : ℝ) * ‖Scomp q a‖ ^ 4 ≤ 8 * ((2 : ℝ) ^ omega q) ^ 4 * (q : ℝ) ^ (-(1 : ℝ) / 3) := by
  have h := Scomp_cube_bound q hq a hcop
  set x := ‖Scomp q a‖
  set w := (2 : ℝ) ^ omega q
  have hx : 0 ≤ x := norm_nonneg _
  have hw : 0 ≤ w := by positivity
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  set t := (q : ℝ) ^ (-(1 : ℝ) / 3)
  have ht3 : t ^ 3 * q = 1 := by
    simp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hQ.ne']
  have ht : 0 ≤ t := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)]
  have h4 : ((q : ℝ) * x ^ 3) ^ 4 ≤ (4 * w ^ 3) ^ 4 := pow_le_pow_left₀ (by positivity) h 4
  have lhs : ((q : ℝ) * x ^ 4) ^ 3 * q = ((q : ℝ) * x ^ 3) ^ 4 := by ring
  have rhs : (8 * w ^ 4 * t) ^ 3 * q = 512 * w ^ 12 := by
    rw [show (8 * w ^ 4 * t) ^ 3 * q = 512 * w ^ 12 * (t ^ 3 * q) by ring, ht3, mul_one]
  have : ((q : ℝ) * x ^ 4) ^ 3 * q ≤ (8 * w ^ 4 * t) ^ 3 * q := by
    rw [lhs, rhs]
    have : (4 * w ^ 3) ^ 4 = 256 * w ^ 12 := by ring
    nlinarith [pow_nonneg hw 12]
  exact le_of_mul_le_mul_right this hQ

/-- **Pointwise fourth-power bound, divisor form.** For all `q ≥ 1`, `gcd(a, q) = 1`:
`q·‖S(q, a)‖⁴ ≤ 8·τ(q)⁴·q^{-1/3}`. -/
theorem Scomp_pointwise (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    (q : ℝ) * ‖Scomp q a‖ ^ 4 ≤ 8 * (q.divisors.card : ℝ) ^ 4 * (q : ℝ) ^ (-(1 : ℝ) / 3) := by
  refine le_trans (Scomp_pointwise_omega q hq a hcop) ?_
  have h2 : (2 : ℝ) ^ omega q ≤ q.divisors.card := by
    exact_mod_cast two_pow_omega_le q hq.ne'
  have : (0 : ℝ) ≤ (q : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  gcongr

end Weyl

#print axioms Weyl.Scomp_eq_zero_of_three_dvd
#print axioms Weyl.Scomp_eq_zero_of_eight_dvd
#print axioms Weyl.Scomp_prime_pow
#print axioms Weyl.Scomp_cube_bound
#print axioms Weyl.Scomp_pointwise_omega
#print axioms Weyl.Scomp_pointwise
