import Proofs.Sevens

/-!
# A split-cubic criterion for sums of seven tetrahedral numbers

Write `Q(x) = (x³ − x)/6`, so that for `x ≥ 0` the values `Q(x)` are the tetrahedral numbers.

**Theorem (`seven_of_split`).** Let `v = 2m + 1` with `3 ∤ v`. Suppose the cubic `x³ − x − 6n`
splits into linear factors modulo `v`, i.e. there are residues `r₁, r₂, r₃ < v` with
`r₁ + r₂ + r₃ ≡ 0`, `r₁r₂ + r₁r₃ + r₂r₃ ≡ −1`, `r₁r₂r₃ ≡ 6n (mod v)`. If

  `v·T(m) + Q(⌊2v/3⌋) ≤ n ≤ v·T(m) + v·T(m+1)`   (`T(k) = k(k+1)/2`),

then `n` is a sum of at most seven tetrahedral numbers.

Ingredients:
* *half-integer pairs*: `Q(m+1+y) + Q(m−y) = v·T(m)/3 + v·T(y)` (summed over three pairs);
* *Gauss's Eureka theorem with bounded summands* (via Legendre's three-square theorem for `8k+3`);
* *Vieta*: since `x³ − x − 6n` has no `x²` term, its three roots sum to `0 (mod v)`, so the least
  root is at most `2v/3`; this keeps the free term `Q(r)` small enough.
-/

set_option linter.mathlibStandardSet false

namespace Tetrahedral

open Simplex Finset Weyl

/-- Three half-integer pairs, multiplied by 24. -/
lemma half_pair24 (m y : ℤ) :
    24 * (Q (m + 1 + y) + Q (m - y)) = ((2 * m + 1) ^ 3 - (2 * m + 1)) + 12 * (2 * m + 1) * (y * (y + 1)) := by
  have h1 := six_Q (m + 1 + y)
  have h2 := six_Q (m - y)
  linear_combination 4 * h1 + 4 * h2

lemma Q_neg_one : Q (-1) = 0 := by unfold Q; norm_num

lemma Q_toNat (z : ℤ) (hz : -1 ≤ z) : Q (z.toNat : ℤ) = Q z := by
  rcases eq_or_lt_of_le hz with h | h
  · rw [← h]; simp [Q]
  · rw [Int.toNat_of_nonneg (by omega)]

/-- `2·T(k) = k(k+1)` for `T(k) = k(k+1)/2`. -/
lemma two_T (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  obtain ⟨j, hj⟩ := (Nat.even_mul_succ_self k).two_dvd
  rw [hj, Nat.mul_div_cancel_left j (by norm_num)]

/-- **Bounded Eureka.** Every `K ≤ T(m+1)` is a sum of three triangular numbers `T(yᵢ)` with
`yᵢ ≤ m + 1`. -/
lemma eureka_bounded (m K : ℕ) (hK : K ≤ (m + 1) * (m + 2) / 2) :
    ∃ y₁ y₂ y₃ : ℕ, y₁ ≤ m + 1 ∧ y₂ ≤ m + 1 ∧ y₃ ≤ m + 1 ∧
      y₁ * (y₁ + 1) + y₂ * (y₂ + 1) + y₃ * (y₃ + 1) = 2 * K := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.threeSquares83 K
  obtain ⟨ha, hb, hc⟩ := GaussEureka.odd_of_sum_eq h
  have hT := two_T (m + 1)
  have hK8 : 8 * K ≤ 4 * ((m + 1) * (m + 2)) := by
    have : 2 * K ≤ 2 * ((m + 1) * (m + 2) / 2) := by omega
    rw [show m + 1 + 1 = m + 2 by ring] at hT
    omega
  have bound : ∀ x : ℕ, x ^ 2 ≤ 8 * K + 3 → x / 2 ≤ m + 1 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have : 2 * m + 4 ≤ x := by omega
    have : (2 * m + 4) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  refine ⟨a / 2, b / 2, c / 2, bound a (by nlinarith), bound b (by nlinarith),
    bound c (by nlinarith), ?_⟩
  have ea : a = 2 * (a / 2) + 1 := by omega
  have eb : b = 2 * (b / 2) + 1 := by omega
  have ec : c = 2 * (c / 2) + 1 := by omega
  rw [ea, eb, ec] at h
  nlinarith

/-- **Seven-term criterion.** With `v = 2m + 1`: if `v ∣ n − Q(r)` and
`v·T(m) + Q(r) ≤ n ≤ v·T(m) + v·T(m+1)`, then `n` is a sum of at most seven tetrahedral numbers. -/
theorem seven_of_root (n m r : ℕ)
    (hdiv : ((2 * m + 1 : ℕ) : ℤ) ∣ (n : ℤ) - Q r)
    (hlo : ((2 * m + 1) * (m * (m + 1) / 2) : ℕ) + Q r ≤ (n : ℤ))
    (hhi : n ≤ (2 * m + 1) * (m * (m + 1) / 2) + (2 * m + 1) * ((m + 1) * (m + 2) / 2)) :
    SumOfAtMost 3 7 n := by
  set v : ℕ := 2 * m + 1 with hv
  set Tm : ℕ := m * (m + 1) / 2 with hTm
  have hTm2 : 2 * Tm = m * (m + 1) := two_T m
  have hr0 : 0 ≤ Q (r : ℤ) := Q_nonneg _ (by positivity)
  -- N = n − Q(r) − v·T(m) is a nonnegative multiple of v
  set N : ℤ := (n : ℤ) - Q r - (v * Tm : ℕ) with hN
  have hN0 : 0 ≤ N := by rw [hN]; push_cast at hlo ⊢; linarith
  have hvN : (v : ℤ) ∣ N := by
    rw [hN]; push_cast
    exact dvd_sub hdiv (dvd_mul_right _ _)
  obtain ⟨K, hK⟩ := hvN
  have hv0 : (0 : ℤ) < v := by rw [hv]; push_cast; omega
  have hK0 : 0 ≤ K := by
    by_contra h; push Not at h
    have : (v : ℤ) * K < 0 := mul_neg_of_pos_of_neg hv0 h
    linarith
  have hKle : K ≤ ((m + 1) * (m + 2) / 2 : ℕ) := by
    have h1 : N ≤ ((v * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) := by
      rw [hN]
      have : (n : ℤ) ≤ ((v * Tm + v * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) := by exact_mod_cast hhi
      push_cast at this ⊢; linarith
    rw [hK] at h1; push_cast at h1
    exact le_of_mul_le_mul_left h1 hv0
  obtain ⟨y₁, y₂, y₃, h1, h2, h3, hy⟩ := eureka_bounded m K.toNat (by omega)
  -- the representation
  have hm : (m : ℤ) = ((v : ℤ) - 1) / 2 := by rw [hv]; push_cast; omega
  have pair : ∀ y : ℕ, 24 * (Q ((m : ℤ) + 1 + y) + Q ((m : ℤ) - y)) =
      ((2 * (m : ℤ) + 1) ^ 3 - (2 * m + 1)) + 12 * (2 * m + 1) * ((y : ℤ) * (y + 1)) :=
    fun y => half_pair24 m y
  have hcube : ((2 * (m : ℤ) + 1) ^ 3 - (2 * m + 1)) = 8 * ((v : ℤ) * Tm) := by
    have : (2 * (Tm : ℤ)) = (m : ℤ) * (m + 1) := by exact_mod_cast hTm2
    rw [hv]; push_cast; nlinarith
  have hyZ : ((y₁ : ℤ) * (y₁ + 1) + y₂ * (y₂ + 1) + y₃ * (y₃ + 1)) = 2 * K := by
    have : ((y₁ * (y₁ + 1) + y₂ * (y₂ + 1) + y₃ * (y₃ + 1) : ℕ) : ℤ) = ((2 * K.toNat : ℕ) : ℤ) := by
      exact_mod_cast hy
    push_cast at this; rw [Int.toNat_of_nonneg hK0] at this; linarith
  have hrep : (n : ℤ) = Q r + (Q ((m : ℤ) + 1 + y₁) + Q ((m : ℤ) - y₁)) +
      (Q ((m : ℤ) + 1 + y₂) + Q ((m : ℤ) - y₂)) + (Q ((m : ℤ) + 1 + y₃) + Q ((m : ℤ) - y₃)) := by
    have p1 := pair y₁
    have p2 := pair y₂
    have p3 := pair y₃
    have hvZ : ((2 * (m : ℤ) + 1)) = v := by rw [hv]; push_cast; ring
    rw [hvZ] at p1 p2 p3 hcube
    have hnN : (n : ℤ) = N + Q r + (v : ℤ) * Tm := by rw [hN]; push_cast; ring
    rw [hK] at hnN
    nlinarith [hyZ]
  have hlist := sumOfAtMost_of_tets [r, (m + 1 + y₁), ((m : ℤ) - y₁).toNat, (m + 1 + y₂),
    ((m : ℤ) - y₂).toNat, (m + 1 + y₃), ((m : ℤ) - y₃).toNat] n ?_
  · simpa using hlist
  have : ((([r, (m + 1 + y₁), ((m : ℤ) - y₁).toNat, (m + 1 + y₂), ((m : ℤ) - y₂).toNat,
      (m + 1 + y₃), ((m : ℤ) - y₃).toNat].map tet).sum : ℕ) : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [Weyl.tet_eq_Q]
    rw [Q_toNat _ (by omega), Q_toNat _ (by omega), Q_toNat _ (by omega), hrep]
    push_cast; ring
  exact_mod_cast this

/-- **Vieta.** If `r₁ + r₂ + r₃ ≡ 0 (mod v)` with `0 ≤ rᵢ < v`, one of the `rᵢ` is at most `2v/3`. -/
lemma vieta_small (v r₁ r₂ r₃ : ℕ) (h1 : r₁ < v) (h2 : r₂ < v) (h3 : r₃ < v)
    (hs : v ∣ r₁ + r₂ + r₃) : 3 * r₁ ≤ 2 * v ∨ 3 * r₂ ≤ 2 * v ∨ 3 * r₃ ≤ 2 * v := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := hs
  have : 2 * v < r₁ + r₂ + r₃ := by omega
  have hk3 : 2 < k := by
    by_contra hk'; push Not at hk'
    have : v * k ≤ v * 2 := Nat.mul_le_mul_left v hk'
    omega
  have : v * 3 ≤ v * k := Nat.mul_le_mul_left v hk3
  omega

/-- A root of the split cubic is a root: `r₁³ − r₁ ≡ 6n (mod v)`. -/
lemma vieta_root (v r₁ r₂ r₃ n : ℤ) (e1 : v ∣ r₁ + r₂ + r₃) (e2 : v ∣ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1)
    (e3 : v ∣ r₁ * r₂ * r₃ - 6 * n) : v ∣ r₁ ^ 3 - r₁ - 6 * n := by
  have : r₁ ^ 3 - r₁ - 6 * n = (r₁ + r₂ + r₃) * r₁ ^ 2 - (r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1) * r₁ +
      (r₁ * r₂ * r₃ - 6 * n) := by ring
  rw [this]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left e1 _) (dvd_mul_of_dvd_left e2 _)) e3

/-- **Split-cubic criterion for seven tetrahedral numbers.** -/
theorem seven_of_split (n m r₁ r₂ r₃ : ℕ) (h3 : ¬ 3 ∣ 2 * m + 1)
    (h1 : r₁ < 2 * m + 1) (h2 : r₂ < 2 * m + 1) (h3' : r₃ < 2 * m + 1)
    (e1 : ((2 * m + 1 : ℕ) : ℤ) ∣ (r₁ : ℤ) + r₂ + r₃)
    (e2 : ((2 * m + 1 : ℕ) : ℤ) ∣ (r₁ : ℤ) * r₂ + r₁ * r₃ + r₂ * r₃ + 1)
    (e3 : ((2 * m + 1 : ℕ) : ℤ) ∣ (r₁ : ℤ) * r₂ * r₃ - 6 * n)
    (hlo : ((2 * m + 1) * (m * (m + 1) / 2) : ℕ) + Q ((2 * (2 * m + 1) / 3 : ℕ) : ℤ) ≤ (n : ℤ))
    (hhi : n ≤ (2 * m + 1) * (m * (m + 1) / 2) + (2 * m + 1) * ((m + 1) * (m + 2) / 2)) :
    SumOfAtMost 3 7 n := by
  set v : ℕ := 2 * m + 1 with hv
  have hcop : IsCoprime ((v : ℕ) : ℤ) 6 := by
    have h2v : ¬ 2 ∣ v := by omega
    have : Nat.Coprime v 6 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      apply Nat.Coprime.mul_right
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2v |>.symm
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
    exact Nat.isCoprime_iff_coprime.mpr this
  -- pick the small root
  have key : ∀ r : ℕ, 3 * r ≤ 2 * v → ((v : ℕ) : ℤ) ∣ (r : ℤ) ^ 3 - r - 6 * n → SumOfAtMost 3 7 n := by
    intro r hr hroot
    apply seven_of_root n m r
    · have h6 : ((v : ℕ) : ℤ) ∣ 6 * ((n : ℤ) - Q r) := by
        have := six_Q (r : ℤ)
        have e : 6 * ((n : ℤ) - Q r) = -((r : ℤ) ^ 3 - r - 6 * n) := by linarith
        rw [e]; exact (dvd_neg).mpr hroot
      exact hcop.dvd_of_dvd_mul_left h6
    · have hrle : (r : ℤ) ≤ ((2 * v / 3 : ℕ) : ℤ) := by
        have : r ≤ 2 * v / 3 := by omega
        exact_mod_cast this
      have := Q_mono (r : ℤ) ((2 * v / 3 : ℕ) : ℤ) (by positivity) hrle
      linarith
    · exact hhi
  rcases vieta_small v r₁ r₂ r₃ h1 h2 h3' (by exact_mod_cast e1) with h | h | h
  · exact key r₁ h (vieta_root _ _ _ _ _ e1 e2 e3)
  · refine key r₂ h (vieta_root _ r₂ r₁ r₃ _ (by convert e1 using 1; ring) (by convert e2 using 1; ring)
      (by convert e3 using 1; ring))
  · refine key r₃ h (vieta_root _ r₃ r₁ r₂ _ (by convert e1 using 1; ring) (by convert e2 using 1; ring)
      (by convert e3 using 1; ring))

/-- Three distinct roots of `x³ − x − c` in a field satisfy the Vieta relations. -/
lemma vieta_of_roots {F : Type*} [Field F] (r₁ r₂ r₃ c : F) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃)
    (h23 : r₂ ≠ r₃) (f1 : r₁ ^ 3 - r₁ = c) (f2 : r₂ ^ 3 - r₂ = c) (f3 : r₃ ^ 3 - r₃ = c) :
    r₁ + r₂ + r₃ = 0 ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ + 1 = 0 ∧ r₁ * r₂ * r₃ = c := by
  have s12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 1 = 0 := by
    have : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 - 1) = 0 := by linear_combination f1 - f2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
  have s13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - 1 = 0 := by
    have : (r₁ - r₃) * (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 - 1) = 0 := by linear_combination f1 - f3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13)
  have e1 : r₁ + r₂ + r₃ = 0 := by
    have : (r₂ - r₃) * (r₁ + r₂ + r₃) = 0 := by linear_combination s12 - s13
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h23)
  have hr3 : r₃ = -r₁ - r₂ := by linear_combination e1
  refine ⟨e1, ?_, ?_⟩
  · rw [hr3]; linear_combination -s12
  · rw [hr3]; linear_combination f1 - r₁ * s12

/-- **Prime version.** If `p = 2m + 1 ≥ 5` is prime, `x³ − x ≡ 6n (mod p)` has three distinct roots,
and `p·T(m) + Q(⌊2p/3⌋) ≤ n ≤ p·T(m) + p·T(m+1)`, then `n` is a sum of at most seven tetrahedral
numbers. -/
theorem seven_of_prime (n m r₁ r₂ r₃ : ℕ) (hp : (2 * m + 1).Prime) (h5 : 5 ≤ 2 * m + 1)
    (h1 : r₁ < 2 * m + 1) (h2 : r₂ < 2 * m + 1) (h3' : r₃ < 2 * m + 1)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (f1 : ((2 * m + 1 : ℕ) : ℤ) ∣ (r₁ : ℤ) ^ 3 - r₁ - 6 * n)
    (f2 : ((2 * m + 1 : ℕ) : ℤ) ∣ (r₂ : ℤ) ^ 3 - r₂ - 6 * n)
    (f3 : ((2 * m + 1 : ℕ) : ℤ) ∣ (r₃ : ℤ) ^ 3 - r₃ - 6 * n)
    (hlo : ((2 * m + 1) * (m * (m + 1) / 2) : ℕ) + Q ((2 * (2 * m + 1) / 3 : ℕ) : ℤ) ≤ (n : ℤ))
    (hhi : n ≤ (2 * m + 1) * (m * (m + 1) / 2) + (2 * m + 1) * ((m + 1) * (m + 2) / 2)) :
    SumOfAtMost 3 7 n := by
  set p := 2 * m + 1 with hpd
  have : Fact p.Prime := ⟨hp⟩
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have cast : ∀ x : ℤ, (p : ℤ) ∣ x ↔ (x : ZMod p) = 0 := fun x =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x p).symm
  have ne : ∀ a b : ℕ, a < p → b < p → a ≠ b → ((a : ℤ) : ZMod p) ≠ ((b : ℤ) : ZMod p) := by
    intro a b ha hb hab heq
    apply hab
    have := congrArg ZMod.val heq
    simp only [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  have g1 := (cast _).mp f1
  have g2 := (cast _).mp f2
  have g3 := (cast _).mp f3
  push_cast at g1 g2 g3
  obtain ⟨v1, v2, v3⟩ := vieta_of_roots ((r₁ : ℤ) : ZMod p) ((r₂ : ℤ) : ZMod p) ((r₃ : ℤ) : ZMod p)
    (6 * (n : ZMod p)) (by exact_mod_cast ne _ _ h1 h2 h12) (by exact_mod_cast ne _ _ h1 h3' h13)
    (by exact_mod_cast ne _ _ h2 h3' h23) (by push_cast; linear_combination g1)
    (by push_cast; linear_combination g2) (by push_cast; linear_combination g3)
  apply seven_of_split n m r₁ r₂ r₃ h3 h1 h2 h3'
  · rw [cast]; push_cast; push_cast at v1; exact v1
  · rw [cast]; push_cast; push_cast at v2; exact v2
  · rw [cast]; push_cast; push_cast at v3; linear_combination v3
  · exact hlo
  · exact hhi

end Tetrahedral

#print axioms Tetrahedral.seven_of_prime
#print axioms Tetrahedral.seven_of_root
#print axioms Tetrahedral.seven_of_split
