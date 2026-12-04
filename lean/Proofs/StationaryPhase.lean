import Proofs.Mordell8

/-!
# Stationary phase for the complete sums `S(q, a)`

Write `g(r) = r³ − r` and `W(N, b) = ∑_{r<N} e(b·g(r)/N)`, so that `S(q, a) = W(6q, a)/(6q)`.
If `N = A·B` with `B ∣ A`, then splitting `r = y + A t` (`y < A`, `t < B`) and using
`g(y + At) ≡ g(y) + A t (3y² − 1) (mod N)` gives

  `W(A B, b) = B · ∑_{y < A, B ∣ b(3y²−1)} e(b g(y)/N)`.

Consequences: `S(q, a) = 0` if `3 ∣ q` or `8 ∣ q` (and `gcd(a, q) = 1`), and
`‖S(p^k, a)‖ ≤ 2 p^{-⌊k/2⌋}` for primes `p ≥ 5`, `k ≥ 2`, `p ∤ a`.
-/

namespace Weyl

open Complex Finset

/-- `W(N, b) = ∑_{r<N} e(b (r³ − r)/N)`. -/
noncomputable def Wsum (N : ℕ) (b : ℤ) : ℂ :=
  ∑ r ∈ range N, e ((b : ℝ) * ((((r : ℤ) ^ 3 - r : ℤ)) : ℝ) / N)

lemma Scomp_eq_Wsum (q : ℕ) (a : ℤ) : Scomp q a = (1 / (6 * q : ℂ)) * Wsum (6 * q) a := by
  rw [Scomp, Wsum]
  refine congrArg _ (sum_congr rfl fun r _ => congrArg e ?_)
  have h := six_Q (r : ℤ)
  have h' : (((r : ℤ) ^ 3 - r : ℤ) : ℝ) = 6 * (Q r : ℝ) := by
    rw [← h]; push_cast; ring
  rw [h']
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  · have : (q : ℝ) ≠ 0 := by positivity
    push_cast; field_simp

lemma sum_range_mul_split (f : ℕ → ℂ) (A B : ℕ) :
    ∑ r ∈ range (A * B), f r = ∑ t ∈ range B, ∑ y ∈ range A, f (A * t + y) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- **Stationary phase.** For `N = A·B` with `B ∣ A`. -/
theorem Wsum_split (A B c : ℕ) (hB : 0 < B) (hA : A = B * c) (b : ℤ) :
    Wsum (A * B) b = (B : ℂ) * ∑ y ∈ (range A).filter
      (fun y : ℕ => (B : ℤ) ∣ b * (3 * (y : ℤ) ^ 2 - 1)),
      e ((b : ℝ) * ((((y : ℤ) ^ 3 - y : ℤ)) : ℝ) / ((A * B : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp [hA, Wsum]
  have hBr : (B : ℝ) ≠ 0 := by positivity
  have hcr : (c : ℝ) ≠ 0 := by positivity
  unfold Wsum
  rw [sum_range_mul_split, sum_comm, mul_sum]
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  have key : ∀ t : ℕ, e ((b : ℝ) * ((((A * t + y : ℕ) : ℤ) ^ 3 - ((A * t + y : ℕ) : ℤ) : ℤ) : ℝ)
        / ((A * B : ℕ) : ℝ)) =
      e ((b : ℝ) * ((((y : ℤ) ^ 3 - y : ℤ)) : ℝ) / ((A * B : ℕ) : ℝ)) *
        e ((t : ℝ) / B * ((b * (3 * (y : ℤ) ^ 2 - 1) : ℤ) : ℝ)) := by
    intro t
    rw [← e_add]
    have hint : e ((b : ℝ) * ((((A * t + y : ℕ) : ℤ) ^ 3 - ((A * t + y : ℕ) : ℤ) : ℤ) : ℝ)
        / ((A * B : ℕ) : ℝ)) = e (((b : ℝ) * ((((y : ℤ) ^ 3 - y : ℤ)) : ℝ) / ((A * B : ℕ) : ℝ) +
          (t : ℝ) / B * ((b * (3 * (y : ℤ) ^ 2 - 1) : ℤ) : ℝ)) +
          ((b * (3 * y * c * t ^ 2 + B * c ^ 2 * t ^ 3) : ℤ) : ℝ)) := by
      congr 1
      subst hA
      push_cast
      field_simp
      ring
    rw [hint, e_add, (e_eq_one_iff _).mpr ⟨_, rfl⟩, mul_one]
  simp only [key, ← mul_sum]
  rw [orth B hB]
  split_ifs <;> simp [mul_comm]


lemma Wsum_eq_zero (A B c : ℕ) (hB : 0 < B) (hA : A = B * c) (b : ℤ)
    (h : ∀ y : ℤ, ¬ (B : ℤ) ∣ b * (3 * y ^ 2 - 1)) : Wsum (A * B) b = 0 := by
  rw [Wsum_split A B c hB hA b]
  have hS : (range A).filter (fun y : ℕ => (B : ℤ) ∣ b * (3 * (y : ℤ) ^ 2 - 1)) = ∅ :=
    filter_false_of_mem (fun y _ => h y)
  rw [hS, sum_empty, mul_zero]

/-- **Vanishing, `3 ∣ q`.** -/
theorem Scomp_eq_zero_of_three_dvd (q : ℕ) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) (h3 : 3 ∣ q) :
    Scomp q a = 0 := by
  obtain ⟨s, rfl⟩ := h3
  have ha : ¬ (3 : ℤ) ∣ a := by
    rintro ⟨u, rfl⟩
    obtain ⟨x, y, hxy⟩ := hcop
    have : (3 : ℤ) ∣ 1 := ⟨x * u + y * s, by push_cast at hxy; linear_combination -hxy⟩
    omega
  rw [Scomp_eq_Wsum, show 6 * (3 * s) = (6 * s) * 3 by ring,
    Wsum_eq_zero (6 * s) 3 (2 * s) (by norm_num) (by ring) a, mul_zero]
  intro y hd
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
  have h2 : (a : ZMod 3) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h1
  generalize (a : ZMod 3) = u at h1 h2
  generalize (y : ZMod 3) = v at h1
  revert u v; decide

/-- **Vanishing, `8 ∣ q`.** -/
theorem Scomp_eq_zero_of_eight_dvd (q : ℕ) (a : ℤ) (hcop : IsCoprime a (q : ℤ)) (h8 : 8 ∣ q) :
    Scomp q a = 0 := by
  obtain ⟨s, rfl⟩ := h8
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := by
    rcases Int.even_or_odd' a with ⟨k, hk | hk⟩
    · subst hk
      obtain ⟨x, y, hxy⟩ := hcop
      have : (2 : ℤ) ∣ 1 := ⟨x * k + y * 4 * s, by push_cast at hxy; linear_combination -hxy⟩
      omega
    · exact ⟨k, hk⟩
  rw [Scomp_eq_Wsum, show 6 * (8 * s) = (12 * s) * 4 by ring,
    Wsum_eq_zero (12 * s) 4 (3 * s) (by norm_num) (by ring) a, mul_zero]
  intro y hd
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
  rw [hk] at h1
  push_cast at h1
  generalize (k : ZMod 4) = u at h1
  generalize (y : ZMod 4) = v at h1
  revert u v; decide

/-- A set of residues `< B c` pairwise congruent mod `B` has at most `c` elements. -/
lemma card_le_of_congr (B c : ℕ) (hB : 0 < B) (T : Finset ℕ) (hT : T ⊆ range (B * c))
    (h : ∀ y ∈ T, ∀ y' ∈ T, (B : ℤ) ∣ (y : ℤ) - y') : #T ≤ c := by
  have := card_le_card_of_injOn (fun y => y / B) (s := T) (t := range c) ?_ ?_
  · simpa using this
  · intro y hy
    have := mem_range.mp (hT hy)
    simp only [coe_range, Set.mem_Iio]
    rw [Nat.div_lt_iff_lt_mul hB]; linarith
  · intro y hy y' hy' he
    simp only at he
    have h1 := Nat.div_add_mod y B
    have h2 := Nat.div_add_mod y' B
    have m1 := Nat.mod_lt y hB
    have m2 := Nat.mod_lt y' hB
    rw [he] at h1
    have hz : (y : ℤ) - y' = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (h y hy y' hy') ?_
      rw [abs_sub_lt_iff]
      have h1' : (y : ℤ) = B * (y' / B : ℕ) + (y % B : ℕ) := by exact_mod_cast h1.symm
      have h2' : (y' : ℤ) = B * (y' / B : ℕ) + (y' % B : ℕ) := by exact_mod_cast h2.symm
      have m1' : ((y % B : ℕ) : ℤ) < B := by exact_mod_cast m1
      have m2' : ((y' % B : ℕ) : ℤ) < B := by exact_mod_cast m2
      constructor <;> linarith [(Nat.cast_nonneg (y % B) : (0:ℤ) ≤ _),
        (Nat.cast_nonneg (y' % B) : (0:ℤ) ≤ _)]
    omega

/-- **Hensel-type count.** For a prime `p ≥ 5`, `p ∤ b`: at most `2c` residues `y < p^e c`
satisfy `p^e ∣ b(3y² − 1)`. -/
lemma card_roots (p e c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (he : 1 ≤ e) (b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b) :
    #((range (p ^ e * c)).filter (fun y : ℕ => ((p ^ e : ℕ) : ℤ) ∣ b * (3 * (y : ℤ) ^ 2 - 1)))
      ≤ 2 * c := by
  set S := (range (p ^ e * c)).filter
    (fun y : ℕ => ((p ^ e : ℕ) : ℤ) ∣ b * (3 * (y : ℤ) ^ 2 - 1))
  rcases S.eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
  · rw [hS]; simp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  have hP3 : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  have hP2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega
  have hcop3b : IsCoprime ((p : ℤ) ^ e) (3 * b) :=
    ((Prime.coprime_iff_not_dvd hP).mpr (fun h => (hP.dvd_or_dvd h).elim hP3 hb)).pow_left
  have hy0S := (mem_filter.mp hy₀).2
  push_cast at hy0S
  have key : ∀ y ∈ S, ((p : ℤ) ^ e ∣ (y : ℤ) - y₀) ∨ ((p : ℤ) ^ e ∣ (y : ℤ) + y₀) := by
    intro y hy
    have hyS := (mem_filter.mp hy).2
    push_cast at hyS
    have hprod : (p : ℤ) ^ e ∣ (3 * b) * (((y : ℤ) - y₀) * ((y : ℤ) + y₀)) := by
      have := dvd_sub hyS hy0S
      have e1 : b * (3 * (y : ℤ) ^ 2 - 1) - b * (3 * (y₀ : ℤ) ^ 2 - 1) =
        (3 * b) * (((y : ℤ) - y₀) * ((y : ℤ) + y₀)) := by ring
      rwa [e1] at this
    have hprod' := hcop3b.dvd_of_dvd_mul_left hprod
    by_cases h1 : (p : ℤ) ∣ (y : ℤ) - y₀
    · left
      have h2 : ¬ (p : ℤ) ∣ (y : ℤ) + y₀ := by
        intro h2
        have h3 : (p : ℤ) ∣ 2 * (y₀ : ℤ) := by
          have := dvd_sub h2 h1
          rwa [show (y : ℤ) + y₀ - (y - y₀) = 2 * y₀ by ring] at this
        have h4 : (p : ℤ) ∣ (y₀ : ℤ) := (hP.dvd_or_dvd h3).resolve_left hP2
        have h5 : (p : ℤ) ∣ b * (3 * (y₀ : ℤ) ^ 2 - 1) :=
          dvd_trans (dvd_pow_self _ (by omega)) hy0S
        have h6 : (p : ℤ) ∣ b * (3 * (y₀ : ℤ) ^ 2) :=
          Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow h4 (by norm_num)) _) _
        have := dvd_sub h6 h5
        rw [show b * (3 * (y₀ : ℤ) ^ 2) - b * (3 * (y₀ : ℤ) ^ 2 - 1) = b by ring] at this
        exact hb this
      have hc : IsCoprime ((p : ℤ) ^ e) ((y : ℤ) + y₀) :=
        ((Prime.coprime_iff_not_dvd hP).mpr h2).pow_left
      exact hc.dvd_of_dvd_mul_right hprod'
    · right
      have hc : IsCoprime ((p : ℤ) ^ e) ((y : ℤ) - y₀) :=
        ((Prime.coprime_iff_not_dvd hP).mpr h1).pow_left
      exact hc.dvd_of_dvd_mul_left hprod'
  set S₁ := S.filter (fun y : ℕ => (p : ℤ) ^ e ∣ (y : ℤ) - y₀)
  set S₂ := S.filter (fun y : ℕ => (p : ℤ) ^ e ∣ (y : ℤ) + y₀)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro y hy
    rcases key y hy with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, h⟩)
  have hSr : ∀ T : Finset ℕ, T ⊆ S → T ⊆ range (p ^ e * c) :=
    fun T hT => hT.trans (filter_subset _ _)
  have c1 : #S₁ ≤ c := by
    refine card_le_of_congr (p ^ e) c hpe S₁ (hSr _ (filter_subset _ _)) ?_
    intro y hy y' hy'
    have := dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hy').2
    push_cast
    rwa [show (y : ℤ) - y₀ - (y' - y₀) = y - y' by ring] at this
  have c2 : #S₂ ≤ c := by
    refine card_le_of_congr (p ^ e) c hpe S₂ (hSr _ (filter_subset _ _)) ?_
    intro y hy y' hy'
    have := dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hy').2
    push_cast
    rwa [show (y : ℤ) + y₀ - (y' + y₀) = y - y' by ring] at this
  calc #S ≤ #(S₁ ∪ S₂) := card_le_card hsub
    _ ≤ #S₁ + #S₂ := card_union_le _ _
    _ ≤ 2 * c := by omega

/-- **Prime powers.** For a prime `p ≥ 5`, `k ≥ 2`, `p ∤ a`: `‖S(p^k, a)‖·p^{⌊k/2⌋} ≤ 2`. -/
theorem Scomp_prime_pow (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hk : 2 ≤ k) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : ‖Scomp (p ^ k) a‖ * (p : ℝ) ^ (k / 2) ≤ 2 := by
  set e' := k / 2
  set m := k - k / 2
  set B := p ^ e'
  set c := 6 * p ^ (m - e')
  set A := 6 * p ^ m
  have hB : 0 < B := pow_pos hp.pos _
  have hAc : A = B * c := by
    have : p ^ m = p ^ e' * p ^ (m - e') := by rw [← pow_add]; congr 1; omega
    simp only [A, B, c]; rw [this]; ring
  have hN : 6 * p ^ k = A * B := by
    simp only [A, B]; rw [show k = m + e' by omega, pow_add]; ring
  have hBBc : B * (2 * c) * B = 12 * p ^ k := by
    simp only [B, c]
    rw [show k = (m - e') + e' + e' by omega, pow_add, pow_add]; ring
  have hcount := card_roots p e' c hp h5 (by omega) a ha
  rw [← hAc] at hcount
  rw [Scomp_eq_Wsum, hN, Wsum_split A B c hB hAc a]
  set S := (range A).filter (fun y : ℕ => (B : ℤ) ∣ a * (3 * (y : ℤ) ^ 2 - 1))
  have hsum : ‖∑ y ∈ S, e ((a : ℝ) * ((((y : ℤ) ^ 3 - y : ℤ)) : ℝ) / ((A * B : ℕ) : ℝ))‖
      ≤ 2 * c := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcount
  have hq : (0 : ℝ) < p ^ k := by exact_mod_cast pow_pos hp.pos k
  rw [norm_mul, norm_mul]
  have hn1 : ‖(1 / (6 * ((p ^ k : ℕ) : ℂ)))‖ = 1 / (6 * (p : ℝ) ^ k) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_natCast]; push_cast; norm_num
  rw [hn1, Complex.norm_natCast]
  have hBr : ((B : ℕ) : ℝ) = (p : ℝ) ^ e' := by simp [B]
  have key : ((B : ℕ) : ℝ) * (2 * c) * B = 12 * (p : ℝ) ^ k := by exact_mod_cast hBBc
  rw [← hBr]
  calc 1 / (6 * (p : ℝ) ^ k) * (B * ‖∑ y ∈ S, e ((a : ℝ) * ((((y : ℤ) ^ 3 - y : ℤ)) : ℝ) /
        ((A * B : ℕ) : ℝ))‖) * B ≤ 1 / (6 * (p : ℝ) ^ k) * (B * (2 * c)) * B := by
        gcongr
    _ = 2 := by
        rw [show 1 / (6 * (p : ℝ) ^ k) * ((B : ℝ) * (2 * c)) * B =
          1 / (6 * (p : ℝ) ^ k) * ((B : ℝ) * (2 * c) * B) by ring, key]
        field_simp; norm_num

end Weyl
