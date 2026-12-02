import Proofs.WatsonEight

/-!
# No congruence obstruction to four tetrahedral numbers

**Theorem.** For every modulus `m ≥ 1` and every `n`, there are `a, b, c, d` with
`tet a + tet b + tet c + tet d ≡ n (mod m)`.

Write `cub y = y³ − y = 6·tet y`. It suffices that four values of `cub` hit `6n` modulo `6m`.

* **Primes `p ≥ 5`.** `cub y + cub (1 − y) = 3y(y − 1)`, so four values give
  `3(Y² − Y + Z² − Z)`, i.e. `(3/4)·((2Y−1)² + (2Z−1)² − 2)`, and every residue mod `p` is a sum of
  two squares. One of `Y`, `1 − Y` has `3y² − 1 ≢ 0`.
* **`p = 2, 3`.** `y = 0` works mod `p`, and `3·0² − 1 = −1` is a unit.
* **Prime powers (Hensel).** `cub (y + t·pᵏ) ≡ cub y + t·pᵏ·(3y² − 1) (mod pᵏ⁺¹)`, so a solution
  whose first argument has `3y² − 1 ≢ 0 (mod p)` lifts from `pᵏ` to `pᵏ⁺¹`.
* **All moduli.** Chinese remainder theorem (`cub` is a polynomial, so it respects congruences).
-/

namespace Tetrahedral

open Simplex

/-- Four values of `cub` hit `6n` modulo `M`, for every `n`. -/
def Loc (M : ℕ) : Prop :=
  ∀ n : ℤ, ∃ a b c d : ℕ, (M : ℤ) ∣ cub a + cub b + cub c + cub d - 6 * n

/-- The same, with `3a² − 1` not divisible by `p`. -/
def LocNS (p M : ℕ) : Prop :=
  ∀ n : ℤ, ∃ a b c d : ℕ, ¬ (p : ℤ) ∣ 3 * (a : ℤ) ^ 2 - 1 ∧
    (M : ℤ) ∣ cub a + cub b + cub c + cub d - 6 * n

/-! ### Hensel lifting -/

lemma hensel (p k y : ℕ) (R : ℤ) (hp : p.Prime) (hk : 1 ≤ k)
    (hns : ¬ (p : ℤ) ∣ 3 * (y : ℤ) ^ 2 - 1) (h : ((p ^ k : ℕ) : ℤ) ∣ cub y - R) :
    ∃ y' : ℕ, y' % p = y % p ∧ ((p ^ (k + 1) : ℕ) : ℤ) ∣ cub y' - R := by
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := h
  have ha : ((3 * (y : ℤ) ^ 2 - 1 : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set t : ℕ := ((-(c : ZMod p)) * ((3 * (y : ℤ) ^ 2 - 1 : ℤ) : ZMod p)⁻¹).val with htdef
  have ht : ((c + t * (3 * (y : ℤ) ^ 2 - 1) : ℤ) : ZMod p) = 0 := by
    have e : ((t : ℕ) : ZMod p) = (-(c : ZMod p)) * ((3 * (y : ℤ) ^ 2 - 1 : ℤ) : ZMod p)⁻¹ := by
      rw [htdef, ZMod.natCast_zmod_val]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, e, mul_assoc, inv_mul_cancel₀ ha]
    ring
  obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ht
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨y + t * p ^ (j + 1), ?_, ?_⟩
  · rw [show t * p ^ (j + 1) = (t * p ^ j) * p by ring, Nat.add_mul_mod_self_right]
  · refine ⟨e + (p : ℤ) ^ j * (3 * y * t ^ 2 + t ^ 3 * (p : ℤ) ^ (j + 1)), ?_⟩
    simp only [cub] at hc ⊢
    push_cast at hc ⊢
    linear_combination hc + (p : ℤ) ^ (j + 1) * he

lemma ns_congr (p y y' : ℕ) (h : y' % p = y % p) (hns : ¬ (p : ℤ) ∣ 3 * (y : ℤ) ^ 2 - 1) :
    ¬ (p : ℤ) ∣ 3 * (y' : ℤ) ^ 2 - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hns ⊢
  have e : ((y' : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := (ZMod.natCast_eq_natCast_iff' y' y p).mpr h
  push_cast at hns ⊢
  rwa [e]

lemma lift_ns (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (h : LocNS p (p ^ k)) :
    LocNS p (p ^ (k + 1)) := by
  intro n
  obtain ⟨a, b, c, d, hns, hdiv⟩ := h n
  obtain ⟨a', ha', hdiv'⟩ := hensel p k a (6 * n - cub b - cub c - cub d) hp hk hns
    (by convert hdiv using 1; ring)
  exact ⟨a', b, c, d, ns_congr p a a' ha' hns, by convert hdiv' using 1; ring⟩

/-! ### Primes -/

lemma not_dvd_neg_one (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ∣ 3 * ((0 : ℕ) : ℤ) ^ 2 - 1 := by
  intro h
  have : (p : ℤ) ∣ 1 := by simpa using h
  have := Int.eq_one_of_dvd_one (by positivity) this
  have := hp.one_lt
  omega

/-- `p = 2` or `3`: all four arguments `0`. -/
lemma base_small (p : ℕ) (hp : p.Prime) (h6 : p ∣ 6) : LocNS p (p ^ 1) := by
  intro n
  refine ⟨0, 0, 0, 0, not_dvd_neg_one p hp, ?_⟩
  simp only [cub, pow_one]
  push_cast
  have : (p : ℤ) ∣ 6 := by exact_mod_cast h6
  simpa using (dvd_mul_of_dvd_left this n).neg_right

lemma zmod_ne_zero (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (h : k < p) : ((k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd hk hd) (by omega)

/-- Primes `p ≥ 5`: two triangular-type pairs and a sum of two squares. -/
lemma base_large (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : LocNS p (p ^ 1) := by
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast zmod_ne_zero p 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast zmod_ne_zero p 3 (by norm_num) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast zmod_ne_zero p 4 (by norm_num) (by omega)
  intro n
  set r : ZMod p := ((6 * n : ℤ) : ZMod p)
  set w : ZMod p := (4 * r + 6) * 3⁻¹ with hw
  have hw3 : 3 * w = 4 * r + 6 := by rw [hw]; field_simp
  obtain ⟨A, B, hAB⟩ := ZMod.sq_add_sq p w
  set Y : ZMod p := (A + 1) * 2⁻¹ with hYd
  set Z : ZMod p := (B + 1) * 2⁻¹ with hZd
  have hY : 2 * Y = A + 1 := by rw [hYd]; field_simp
  have hZ : 2 * Z = B + 1 := by rw [hZd]; field_simp
  -- the four arguments Y, 1 − Y, Z, 1 − Z hit r
  have key : ∀ U : ZMod p, U = Y ∨ U = 1 - Y →
      U ^ 3 - U + ((1 - U) ^ 3 - (1 - U)) + (Z ^ 3 - Z) + ((1 - Z) ^ 3 - (1 - Z)) = r := by
    intro U hU
    have hsum : Y ^ 3 - Y + ((1 - Y) ^ 3 - (1 - Y)) + (Z ^ 3 - Z) + ((1 - Z) ^ 3 - (1 - Z)) = r := by
      have : 4 * (Y ^ 3 - Y + ((1 - Y) ^ 3 - (1 - Y)) + (Z ^ 3 - Z) + ((1 - Z) ^ 3 - (1 - Z)) - r)
          = 0 := by
        linear_combination 3 * (2 * Y + A - 1) * hY + 3 * (2 * Z + B - 1) * hZ + 3 * hAB + hw3
      have := (mul_eq_zero.mp this).resolve_left h4
      exact sub_eq_zero.mp this
    rcases hU with rfl | rfl
    · exact hsum
    · rw [← hsum]; ring
  -- one of Y, 1 − Y is nonsingular
  have hns : ∃ U : ZMod p, (U = Y ∨ U = 1 - Y) ∧ 3 * U ^ 2 - 1 ≠ 0 := by
    by_cases hy : 3 * Y ^ 2 - 1 = 0
    · refine ⟨1 - Y, Or.inr rfl, fun h => ?_⟩
      have e1 : 3 * (2 * Y - 1) = 0 := by linear_combination hy - h
      have e2 : 2 * Y - 1 = 0 := (mul_eq_zero.mp e1).resolve_left h3
      have : (1 : ZMod p) = 0 := by linear_combination (-4) * hy + 3 * (2 * Y + 1) * e2
      exact one_ne_zero this
    · exact ⟨Y, Or.inl rfl, hy⟩
  obtain ⟨U, hU, hUns⟩ := hns
  refine ⟨U.val, (1 - U).val, Z.val, (1 - Z).val, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [ZMod.natCast_zmod_val]
  · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [cub]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [key U hU]
    simp [r]

lemma locNS_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : LocNS p (p ^ k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_cases h6 : p ∣ 6
    · exact base_small p hp h6
    · apply base_large p hp
      by_contra hlt
      interval_cases p <;> simp_all (config := {decide := true})
  | succ k hk ih => exact lift_ns p k hp hk ih

/-! ### All moduli -/

lemma loc_mul (a b : ℕ) (hab : Nat.Coprime a b) (ha : Loc a) (hb : Loc b) : Loc (a * b) := by
  intro n
  obtain ⟨a1, b1, c1, d1, h1⟩ := ha n
  obtain ⟨a2, b2, c2, d2, h2⟩ := hb n
  obtain ⟨x1, hx1a, hx1b⟩ := Nat.chineseRemainder hab a1 a2
  obtain ⟨x2, hx2a, hx2b⟩ := Nat.chineseRemainder hab b1 b2
  obtain ⟨x3, hx3a, hx3b⟩ := Nat.chineseRemainder hab c1 c2
  obtain ⟨x4, hx4a, hx4b⟩ := Nat.chineseRemainder hab d1 d2
  refine ⟨x1, x2, x3, x4, ?_⟩
  have e : ∀ u1 u2 u3 u4 : ℕ, cub x1 + cub x2 + cub x3 + cub x4 - 6 * n =
      (cub u1 + cub u2 + cub u3 + cub u4 - 6 * n) + (cub x1 - cub u1) + (cub x2 - cub u2) +
      (cub x3 - cub u3) + (cub x4 - cub u4) := fun _ _ _ _ => by ring
  have hA : (a : ℤ) ∣ cub x1 + cub x2 + cub x3 + cub x4 - 6 * n := by
    rw [e a1 b1 c1 d1]
    exact dvd_add (dvd_add (dvd_add (dvd_add h1 (cub_cong a _ _ hx1a)) (cub_cong a _ _ hx2a))
      (cub_cong a _ _ hx3a)) (cub_cong a _ _ hx4a)
  have hB : (b : ℤ) ∣ cub x1 + cub x2 + cub x3 + cub x4 - 6 * n := by
    rw [e a2 b2 c2 d2]
    exact dvd_add (dvd_add (dvd_add (dvd_add h2 (cub_cong b _ _ hx1b)) (cub_cong b _ _ hx2b))
      (cub_cong b _ _ hx3b)) (cub_cong b _ _ hx4b)
  push_cast
  exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd hA hB

lemma loc_all : ∀ M : ℕ, 0 < M → Loc M := by
  intro M
  induction M using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ n
    obtain ⟨a, b, c, d, -, h⟩ := locNS_prime_pow p k hp hk n
    exact ⟨a, b, c, d, h⟩
  | zero => intro h; omega
  | one => intro _ n; exact ⟨0, 0, 0, 0, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro _; exact loc_mul a b hab (iha (by omega)) (ihb (by omega))

/-- **No congruence obstruction.** For every modulus `m ≥ 1` and every `n`, some four tetrahedral
numbers add up to `n` modulo `m`. -/
theorem local_four (m : ℕ) (hm : 0 < m) (n : ℕ) :
    ∃ a b c d : ℕ, tet a + tet b + tet c + tet d ≡ n [MOD m] := by
  obtain ⟨a, b, c, d, h⟩ := loc_all (6 * m) (by omega) n
  refine ⟨a, b, c, d, ?_⟩
  rw [Nat.modEq_iff_dvd]
  have ha := six_mul_tet_int a
  have hb := six_mul_tet_int b
  have hc := six_mul_tet_int c
  have hd := six_mul_tet_int d
  have e : cub a + cub b + cub c + cub d - 6 * (n : ℤ) =
      6 * -((n : ℤ) - ((tet a + tet b + tet c + tet d : ℕ) : ℤ)) := by
    simp only [cub]; push_cast; linear_combination -ha - hb - hc - hd
  rw [e] at h
  push_cast at h
  have h6 : ((6 : ℤ) * m) ∣ 6 * -((n : ℤ) - ((tet a + tet b + tet c + tet d : ℕ) : ℤ)) := by
    push_cast; exact h
  have := (mul_dvd_mul_iff_left (by norm_num : (6 : ℤ) ≠ 0)).mp h6
  push_cast at this ⊢
  exact (dvd_neg.mp this)

end Tetrahedral

#print axioms Tetrahedral.local_four
