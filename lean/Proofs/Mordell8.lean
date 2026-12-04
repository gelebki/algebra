import Proofs.Mordell

/-!
# A summable majorant for `q·|S(q, a)|⁸`

For four variables the variance argument needs `q·|S(q, a)|⁸ ≤ g₄(q)` with `g₄` summable.
Weyl's bound alone gives only `q^{-4/5}`; we use multiplicativity of the complete sums:

* `q = q₁·q₂` with `q₁` the `{2,3}`-part, `q₂` coprime to `6` (`Scomp_mul`);
* `q₂` splits into prime powers (again `Scomp_mul`);
* primes `p ≥ 5` (exponent `1`): Mordell, `p·|S|⁸ ≤ 36^{4/3}·p^{-5/3}`;
* prime powers with exponent `≥ 2`, and `q₁`: `S4_bound`, `q·|S|⁸ ≤ C_s²·q^{-4/5}`.

The majorant `g₄ = C_s²·F₄` with `F₄` multiplicative; `∑ F₄ < ∞` by the Euler product over
smooth numbers: `∑_{n ≤ N} F₄(n) ≤ ∏_{p ≤ N} (1 + t_p) ≤ exp(∑_p t_p)`, `t_p ≪ p^{-8/5}`.
-/

namespace Weyl

open Complex Finset

/-- `r(p) = p^{-4/5}`. -/
noncomputable def rp (p : ℕ) : ℝ := (p : ℝ) ^ (-(4 / 5 : ℝ))

/-- `36^{4/3}`. -/
noncomputable def AM : ℝ := (36 : ℝ) ^ ((4 : ℝ) / 3)

/-- The local factor at `p^k`. -/
noncomputable def w4 (p k : ℕ) : ℝ :=
  if k = 0 then 1 else if p < 5 then rp p ^ k else if k = 1 then AM * (p : ℝ) ^ (-(5 / 3 : ℝ))
  else Cs ^ 2 * rp p ^ k

/-- The multiplicative function `F₄(q) = ∏_{p^k ∥ q} w₄(p, k)`. -/
noncomputable def F4 (q : ℕ) : ℝ := q.factorization.prod w4

/-- The summable majorant `g₄ = C_s²·F₄`. -/
noncomputable def g4 (q : ℕ) : ℝ := Cs ^ 2 * F4 q

lemma rp_nonneg (p : ℕ) : 0 ≤ rp p := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma AM_pos : 0 < AM := by unfold AM; positivity

lemma w4_nonneg (p k : ℕ) : 0 ≤ w4 p k := by
  unfold w4
  have := rp_nonneg p
  have := AM_pos
  split_ifs <;> positivity

lemma F4_nonneg (q : ℕ) : 0 ≤ F4 q := by
  unfold F4 Finsupp.prod
  exact prod_nonneg fun p _ => w4_nonneg _ _

lemma g4_nonneg (q : ℕ) : 0 ≤ g4 q := by unfold g4; have := F4_nonneg q; positivity

lemma F4_one : F4 1 = 1 := by simp [F4]

lemma F4_mul {m n : ℕ} (h : Nat.Coprime m n) : F4 (m * n) = F4 m * F4 n := by
  unfold F4
  rw [Nat.factorization_mul_of_coprime h]
  apply Finsupp.prod_add_index_of_disjoint
  rw [Nat.support_factorization, Nat.support_factorization]
  exact h.disjoint_primeFactors

lemma F4_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : F4 (p ^ k) = w4 p k := by
  unfold F4
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  simp [w4]

lemma rp_pow (p k : ℕ) : ((p ^ k : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) = rp p ^ k := by
  unfold rp
  push_cast
  rw [Real.rpow_pow_comm (Nat.cast_nonneg _)]

/-- `F₄(n) = n^{-4/5}` for `n` with all prime factors `< 5`. -/
lemma F4_smooth (n : ℕ) (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p < 5) :
    F4 n = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
  have hm := Nat.multiplicative_factorization (fun n : ℕ => (n : ℝ) ^ (-(4 / 5 : ℝ)))
    (fun x y _ => by push_cast; exact Real.mul_rpow (by positivity) (by positivity))
    (by simp) hn
  rw [hm, F4]
  apply Finsupp.prod_congr
  intro p hp
  have hp5 := h p (by rwa [Nat.support_factorization] at hp)
  have hk : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  simp only [w4, hk, hp5, ite_false, ite_true]
  rw [rp_pow]

/-! ### The local bounds -/

/-- From Weyl: `q·|S(q, a)|⁸ ≤ C_s²·q^{-4/5}`. -/
lemma S8_weyl (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    (q : ℝ) * ‖Scomp q a‖ ^ 8 ≤ Cs ^ 2 * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
  have h := S4_bound q hq a hcop
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h8 : ‖Scomp q a‖ ^ 8 ≤ (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ 2 := by
    rw [show ‖Scomp q a‖ ^ 8 = (‖Scomp q a‖ ^ 4) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) h 2
  have e : (q : ℝ) * (Cs * ((q : ℝ) ^ ((1 : ℝ) / 10) / q)) ^ 2 =
      Cs ^ 2 * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
    rw [mul_pow, div_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 10)) 2,
      ← Real.rpow_mul hq0.le,
      show (-(4 / 5 : ℝ)) = (1 / 10 * ((2 : ℕ) : ℝ)) - 1 by norm_num,
      Real.rpow_sub_one hq0.ne']
    field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_left h8 hq0.le

/-- From Mordell: `p·|S(p, a)|⁸ ≤ 36^{4/3}·p^{-5/3}` for primes `p ≥ 5`, `p ∤ a`. -/
lemma S8_prime (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℝ) * ‖Scomp p a‖ ^ 8 ≤ AM * (p : ℝ) ^ (-(5 / 3 : ℝ)) := by
  have h6 := Mordell.Scomp_prime p h5 a ha
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set x := ‖Scomp p a‖
  have hx : 0 ≤ x := norm_nonneg _
  have e8 : x ^ 8 = (x ^ 6) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx, ← Real.rpow_natCast]; norm_num
  have h8 : x ^ 8 ≤ AM * (p : ℝ) ^ (-(8 / 3 : ℝ)) := by
    rw [e8]
    refine le_trans (Real.rpow_le_rpow (by positivity) h6 (by norm_num)) (le_of_eq ?_)
    rw [Real.div_rpow (by norm_num) (by positivity), AM, ← Real.rpow_natCast (p : ℝ) 2,
      ← Real.rpow_mul hp0.le, div_eq_mul_inv, ← Real.rpow_neg hp0.le]
    norm_num
  calc (p : ℝ) * x ^ 8 ≤ (p : ℝ) * (AM * (p : ℝ) ^ (-(8 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h8 hp0.le
    _ = AM * ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(8 / 3 : ℝ))) := by rw [Real.rpow_one]; ring
    _ = AM * (p : ℝ) ^ (-(5 / 3 : ℝ)) := by
        rw [← Real.rpow_add hp0]; norm_num

/-- Multiplicativity of the bound: from bounds at `m` and `n` (`gcd(6m, n) = 1`) to `mn`. -/
lemma S8_split (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hco : Nat.Coprime (6 * m) n) (Bm Bn : ℝ)
    (hBm : ∀ a : ℤ, IsCoprime a (m : ℤ) → (m : ℝ) * ‖Scomp m a‖ ^ 8 ≤ Bm)
    (hBn : ∀ a : ℤ, IsCoprime a (n : ℤ) → (n : ℝ) * ‖Scomp n a‖ ^ 8 ≤ Bn)
    (a : ℤ) (ha : IsCoprime a ((m * n : ℕ) : ℤ)) :
    ((m * n : ℕ) : ℝ) * ‖Scomp (m * n) a‖ ^ 8 ≤ Bm * Bn := by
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
  calc (m : ℝ) * n * (‖Scomp m (a * v)‖ ^ 8 * ‖Scomp n (a * u)‖ ^ 8)
      = ((m : ℝ) * ‖Scomp m (a * v)‖ ^ 8) * ((n : ℝ) * ‖Scomp n (a * u)‖ ^ 8) := by ring
    _ ≤ Bm * Bn := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

/-- The bound for `q` coprime to `6`: `q·|S(q, a)|⁸ ≤ F₄(q)`. -/
lemma S8_cop6 : ∀ q : ℕ, Nat.Coprime q 6 → ∀ a : ℤ, IsCoprime a (q : ℤ) →
    (q : ℝ) * ‖Scomp q a‖ ^ 8 ≤ F4 q := by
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
    rw [F4_prime_pow hp]
    have hn5 : ¬ p < 5 := by omega
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      simp only [w4, hn5, one_ne_zero, ite_false, ite_true, pow_one] at ha ⊢
      have : Fact p.Prime := ⟨hp⟩
      refine S8_prime p h5 a fun hd => ?_
      have hu := ha.isUnit_of_dvd' hd (dvd_refl _)
      rw [Int.isUnit_iff] at hu
      have := hp.two_le
      rcases hu with h | h <;> omega
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp only [w4, hn5, hk0, hk1, ite_false]
      rw [← rp_pow]
      exact S8_weyl (p ^ k) (pow_pos hp.pos k) a ha
  | zero => intro h; norm_num at h
  | one =>
    intro _ a _
    rw [F4_one]
    have := norm_Scomp_le 1 one_pos a
    simp only [Nat.cast_one, one_mul]
    exact pow_le_one₀ (norm_nonneg _) this
  | coprime m n hm hn hmn ihm ihn =>
    intro h6 a ha
    have hm6 : Nat.Coprime m 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right m n) h6
    have hn6 : Nat.Coprime n 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left n m) h6
    have hco : Nat.Coprime (6 * m) n := Nat.coprime_mul_iff_left.mpr ⟨hn6.symm, hmn⟩
    rw [F4_mul hmn]
    exact S8_split m n (by omega) (by omega) hco _ _ (ihm hm6) (ihn hn6) a ha

/-- **The key bound.** `q·|S(q, a)|⁸ ≤ g₄(q)` for `q ≥ 1`, `gcd(a, q) = 1`. -/
theorem S8_bound (q : ℕ) (hq : 0 < q) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) :
    (q : ℝ) * ‖Scomp q a‖ ^ 8 ≤ g4 q := by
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
  have hc12 : Nat.Coprime q₁ q₂ := Nat.Coprime.coprime_dvd_left (dvd_mul_left q₁ 6) hco
  have hF1 : F4 q₁ = (q₁ : ℝ) ^ (-(4 / 5 : ℝ)) := by
    apply F4_smooth q₁ hq1.ne'
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ 6 := hpp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hp)
      (Nat.gcd_dvd_right _ _))
    have := Nat.le_of_dvd (by norm_num) hpd
    by_contra hlt
    interval_cases p <;> revert hpd hpp <;> decide
  have key := S8_split q₁ q₂ hq1 hq2 hco (Cs ^ 2 * F4 q₁) (F4 q₂)
    (fun b hb => by rw [hF1]; exact S8_weyl q₁ hq1 b hb)
    (S8_cop6 q₂ h2) a (by rw [hq12]; exact hcop)
  rw [hq12] at key
  refine le_trans key (le_of_eq ?_)
  rw [g4, ← hq12, F4_mul hc12]; ring

/-! ### Summability of `F₄` -/

lemma rp_lt_one (p : ℕ) (hp : 2 ≤ p) : rp p < 1 := by
  unfold rp
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < p by omega)) (by norm_num)

lemma rp_le_half (n : ℕ) (hn : 4 ≤ n) : rp n ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (4 / 5 : ℝ) := by
    have hs : (2 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Real.sqrt_eq_rpow] at hs
    exact le_trans hs (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  unfold rp
  rw [Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ (by norm_num) h2

/-- The local sums `t_n = ∑_{k ≥ 1} w₄(n, k)`. -/
noncomputable def t4 (n : ℕ) : ℝ := ∑' k, w4 n (k + 1)

lemma w4_summable (p : ℕ) (hp : 2 ≤ p) : Summable (fun k => w4 p k) := by
  rw [← summable_nat_add_iff 2]
  have hr0 := rp_nonneg p
  have hr1 := rp_lt_one p hp
  refine Summable.of_nonneg_of_le (fun k => w4_nonneg _ _) (fun k => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (1 + Cs ^ 2))
  have hk : rp p ^ (k + 2) ≤ rp p ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  have hk0 : 0 ≤ rp p ^ (k + 2) := by positivity
  have hc : 0 ≤ Cs ^ 2 := by positivity
  unfold w4
  simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ite_false]
  split_ifs <;> nlinarith

lemma t4_le (n : ℕ) (hn : 5 ≤ n) :
    t4 n ≤ 2 * (AM + 2 * Cs ^ 2) * ((n : ℝ) ^ (8 / 5 : ℝ))⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set D := AM + 2 * Cs ^ 2
  set z := ((n : ℝ) ^ (8 / 5 : ℝ))⁻¹
  have hz : z = (n : ℝ) ^ (-(8 / 5 : ℝ)) := by rw [Real.rpow_neg hn0.le]
  have hr0 := rp_nonneg n
  have hrh := rp_le_half n (by omega)
  have hr2 : rp n ^ 2 = z := by
    rw [hz, rp, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hAM := AM_pos
  have hterm : ∀ k, w4 n (k + 1) ≤ D * z * (1 / 2) ^ k := by
    intro k
    have hn5 : ¬ n < 5 := by omega
    rcases k with _ | j
    · simp only [w4, hn5, one_ne_zero, ite_false, ite_true, zero_add, pow_zero, mul_one]
      have : (n : ℝ) ^ (-(5 / 3 : ℝ)) ≤ z := by
        rw [hz]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hz0 : 0 ≤ z := by positivity
      have : AM * (n : ℝ) ^ (-(5 / 3 : ℝ)) ≤ AM * z := mul_le_mul_of_nonneg_left this hAM.le
      nlinarith
    · simp only [w4, hn5, show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 1 by omega, ite_false]
      have hj : rp n ^ (j + 1 + 1) = z * rp n ^ j := by rw [← hr2]; ring
      have hj2 : rp n ^ j ≤ (1 / 2) ^ j := pow_le_pow_left₀ hr0 hrh j
      rw [hj, show (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j * (1 / 2) from pow_succ _ _]
      have hz0 : 0 ≤ z := by positivity
      have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      have hc : 0 ≤ Cs ^ 2 := by positivity
      have h1 : Cs ^ 2 * (z * rp n ^ j) ≤ Cs ^ 2 * (z * (1 / 2) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj2 hz0) hc
      have h2 : Cs ^ 2 * (z * (1 / 2) ^ j) ≤ D * z * ((1 / 2) ^ j * (1 / 2)) := by
        simp only [D]; nlinarith [mul_nonneg hz0 this]
      linarith
  have hsum : Summable (fun k => D * z * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hw : Summable (fun k => w4 n (k + 1)) :=
    (summable_nat_add_iff 1).mpr (w4_summable n (by omega))
  calc t4 n ≤ ∑' k, D * z * (1 / 2 : ℝ) ^ k := hw.tsum_le_tsum hterm hsum
    _ = 2 * D * z := by rw [tsum_mul_left, tsum_geometric_two]; ring

lemma t4_nonneg (n : ℕ) : 0 ≤ t4 n := tsum_nonneg fun _ => w4_nonneg _ _

lemma t4_summable : Summable t4 := by
  rw [← summable_nat_add_iff 5]
  have hs : Summable (fun n : ℕ => ((((n + 5 : ℕ) : ℝ)) ^ (8 / 5 : ℝ))⁻¹) :=
    (summable_nat_add_iff 5).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun n => t4_nonneg _) (fun n => t4_le (n + 5) (by omega))
    (hs.mul_left _)

lemma F4_summable_pow (p : ℕ) (hp : p.Prime) : Summable (fun k => ‖F4 (p ^ k)‖) := by
  simp only [F4_prime_pow hp, Real.norm_of_nonneg (w4_nonneg _ _)]
  exact w4_summable p hp.two_le

lemma tsum_F4_prime (p : ℕ) (hp : p.Prime) : ∑' k, F4 (p ^ k) ≤ Real.exp (t4 p) := by
  simp only [F4_prime_pow hp]
  rw [(w4_summable p hp.two_le).tsum_eq_zero_add]
  have : w4 p 0 = 1 := by simp [w4]
  rw [this, add_comm]
  exact Real.add_one_le_exp _

theorem F4_summable : Summable F4 := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := Real.exp (∑' n, t4 n)) (fun n => F4_nonneg _) ?_
  intro N
  have hE := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := F4) F4_one (fun h => F4_mul h) (fun hp => F4_summable_pow _ hp) (N + 1)
  set S := (N + 1).smoothNumbers
  have hS1 : Summable (S.indicator F4) := by
    rw [← summable_subtype_iff_indicator]
    have := hE.1
    simp only [Real.norm_of_nonneg (F4_nonneg _)] at this
    exact this
  have hval : ∑' m, S.indicator F4 m = ∏ p ∈ (N + 1).primesBelow, ∑' k, F4 (p ^ k) := by
    rw [← _root_.tsum_subtype, hE.2.tsum_eq]
  have h1 : ∑ i ∈ range N, F4 (i + 1) = ∑ m ∈ (range N).image (· + 1), S.indicator F4 m := by
    rw [sum_image (fun a _ b _ h => by simpa using h)]
    refine sum_congr rfl fun i hi => ?_
    have hmem : i + 1 ∈ S := by
      rw [Nat.mem_smoothNumbers']
      intro p _ hpd
      have := Nat.le_of_dvd (by omega) hpd
      have := mem_range.mp hi
      omega
    rw [Set.indicator_of_mem hmem]
  have h2 : ∑ m ∈ (range N).image (· + 1), S.indicator F4 m ≤ ∑' m, S.indicator F4 m :=
    hS1.sum_le_tsum _ (fun m _ => Set.indicator_nonneg (fun m _ => F4_nonneg m) m)
  have h3 : ∏ p ∈ (N + 1).primesBelow, ∑' k, F4 (p ^ k) ≤
      ∏ p ∈ (N + 1).primesBelow, Real.exp (t4 p) :=
    Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun k => F4_nonneg _)
      (fun p hp => tsum_F4_prime p (Nat.prime_of_mem_primesBelow hp))
  have h4 : ∏ p ∈ (N + 1).primesBelow, Real.exp (t4 p) ≤ Real.exp (∑' n, t4 n) := by
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (t4_summable.sum_le_tsum _ (fun n _ => t4_nonneg n))
  rw [h1]
  linarith

theorem g4_summable : Summable g4 := F4_summable.mul_left _

/-- **The tail is small:** for every `η > 0` there is `Q₁` with `∑_{Q₁ < q ≤ P} g₄(q) ≤ η`. -/
theorem tail4_small (η : ℝ) (hη : 0 < η) : ∃ Q₁ : ℕ, ∀ P : ℕ, ∑ q ∈ Ioc Q₁ P, g4 q ≤ η := by
  have ht := tendsto_sum_nat_add g4
  obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  refine ⟨i, fun P => ?_⟩
  have hsum : Summable (fun k => g4 (k + (i + 1))) := (summable_nat_add_iff (i + 1)).mpr g4_summable
  have hsub : ∑ q ∈ Ioc i P, g4 q = ∑ k ∈ range (P - i), g4 (k + (i + 1)) := by
    rw [show Ioc i P = (range (P - i)).image (fun k => k + (i + 1)) by
      ext q; simp only [mem_Ioc, mem_image, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨q - (i + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega, sum_image (fun a _ b _ h => by simpa using h)]
  rw [hsub]
  have hle := hsum.sum_le_tsum (range (P - i)) (fun k _ => g4_nonneg _)
  have h1 := hi (i + 1) (by omega)
  have h2 : ∑' k, g4 (k + (i + 1)) ≤ ∑' k, g4 (k + i) := by
    have hs2 : Summable (fun k => g4 (k + i)) := (summable_nat_add_iff i).mpr g4_summable
    rw [hs2.tsum_eq_zero_add]
    have : ∑' k, g4 (k + 1 + i) = ∑' k, g4 (k + (i + 1)) := by congr 1; ext k; ring_nf
    rw [this]; linarith [g4_nonneg (0 + i)]
  linarith

end Weyl

#print axioms Weyl.S8_bound
#print axioms Weyl.g4_summable
#print axioms Weyl.tail4_small
