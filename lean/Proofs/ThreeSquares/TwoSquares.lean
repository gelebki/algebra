import Mathlib

/-!
# The two-squares step of Ankeny's proof

Setting: `m` squarefree, `q` a prime with `q ≡ 1 (mod 4)` and `m ∣ 2q + 1`, and
a natural number `N` with

  N = m − R²   and   2q · N = A² + m y².

Then `N` is a sum of two squares. We check Mathlib's criterion: every prime `p ≡ 3 (mod 4)`
divides `N` to an even power.
-/

namespace ThreeSquares

/-- Descent: if `−m` is not a square mod `p` and `p ∤ 2q`, then `2q·N = A² + m y²` forces
`p` to divide `N` to an even power. -/
theorem even_padicValNat_of_eq (p q : ℕ) [hp : Fact p.Prime] (m : ℤ)
    (hpq : ¬ (p : ℤ) ∣ 2 * q) (hns : ¬ IsSquare (((-m : ℤ) : ZMod p))) :
    ∀ (N : ℕ) (A y : ℤ), 2 * q * (N : ℤ) = A ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A y hN
  rw [Nat.padicValNat_def]
  by_cases hpN : p ∣ N
  swap
  · rw [multiplicity_eq_zero_of_not_dvd hpN]
    exact ⟨0, rfl⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    rw [multiplicity_zero_right]
    exact ⟨0, rfl⟩
  have hpNZ : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hpN
  have hsum : (p : ℤ) ∣ A ^ 2 + m * y ^ 2 := by
    rw [← hN]
    exact dvd_mul_of_dvd_right hpNZ _
  have hpy : (p : ℤ) ∣ y := by
    by_contra hy
    apply hns
    have h0 : (A : ZMod p) ^ 2 + (m : ZMod p) * (y : ZMod p) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hsum
      push_cast at this
      exact this
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(A : ZMod p) / y, ?_⟩
    push_cast
    field_simp
    linear_combination -h0
  have hpA : (p : ℤ) ∣ A := by
    have h2 : (p : ℤ) ∣ m * y ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) _
    have : (p : ℤ) ∣ A ^ 2 := by
      have := dvd_sub hsum h2
      simpa using this
    exact hpZ.dvd_of_dvd_pow this
  obtain ⟨A', rfl⟩ := hpA
  obtain ⟨y', rfl⟩ := hpy
  obtain ⟨N1, rfl⟩ := hpN
  have h1 : 2 * q * (N1 : ℤ) = p * (A' ^ 2 + m * y' ^ 2) := by
    have : (p : ℤ) * (2 * q * N1) = p * (p * (A' ^ 2 + m * y' ^ 2)) := by
      push_cast at hN
      linear_combination hN
    exact mul_left_cancel₀ hp0 this
  have hpN1 : p ∣ N1 := by
    have : (p : ℤ) ∣ 2 * q * N1 := ⟨_, h1⟩
    rcases hpZ.dvd_or_dvd this with h | h
    · exact absurd h hpq
    · exact Int.natCast_dvd_natCast.mp h
  obtain ⟨N2, rfl⟩ := hpN1
  have h2 : 2 * q * (N2 : ℤ) = A' ^ 2 + m * y' ^ 2 := by
    have : (p : ℤ) * (2 * q * N2) = p * (A' ^ 2 + m * y' ^ 2) := by
      push_cast at h1
      linear_combination h1
    exact mul_left_cancel₀ hp0 this
  have hN2 : N2 ≠ 0 := by
    rintro rfl
    simp at hN0
  have hpne : p ≠ 0 := hp.out.ne_zero
  have hlt : N2 < p * (p * N2) := by
    have h2p := hp.out.two_le
    have hN2p : 0 < N2 := Nat.pos_of_ne_zero hN2
    have : N2 < p * N2 := by nlinarith
    have : p * N2 ≤ p * (p * N2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨k, hk⟩ := ih N2 hlt A' y' h2
  rw [Nat.padicValNat_def] at hk
  have hpP : Prime p := hp.out.prime
  have hp1 : p ≠ 1 := hp.out.ne_one
  have hN2p : 0 < N2 := Nat.pos_of_ne_zero hN2
  rw [multiplicity_mul hpP (Nat.finiteMultiplicity_iff.mpr ⟨hp1, by positivity⟩),
    multiplicity_mul hpP (Nat.finiteMultiplicity_iff.mpr ⟨hp1, by positivity⟩),
    Nat.Prime.multiplicity_self]
  exact ⟨k + 1, by omega⟩

/-- `N` is a sum of two squares. -/
theorem sum_two_sq (m q : ℕ) (hm : Squarefree m) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hdiv : (m : ℤ) ∣ 2 * q + 1) (N : ℕ) (R A y : ℤ) (hNR : (N : ℤ) = m - R ^ 2)
    (hNA : 2 * q * (N : ℤ) = A ^ 2 + m * y ^ 2) : ∃ c d : ℕ, N = c ^ 2 + d ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hneg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hpq : ¬ (p : ℤ) ∣ 2 * q := by
    intro h
    rcases hpZ.dvd_or_dvd h with h2 | h2
    · have : p ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · have : p ∣ q := by exact_mod_cast h2
      have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp this
      omega
  have hNp : ((N : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hpN
  by_cases hpm : (p : ℤ) ∣ m
  · -- p ∣ m: impossible
    exfalso
    obtain ⟨m1, hm1⟩ := hpm
    have hpm1 : ¬ (p : ℤ) ∣ m1 := by
      rintro ⟨m2, rfl⟩
      have hpp' : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m2, by push_cast; rw [hm1]; ring⟩
        exact_mod_cast this
      have := hm p hpp'
      exact hpp.ne_one (Nat.isUnit_iff.mp this)
    have hpR : (p : ℤ) ∣ R := by
      have : (p : ℤ) ∣ R ^ 2 := by
        have e : R ^ 2 = m - N := by linarith
        rw [e]
        exact dvd_sub ⟨m1, hm1⟩ (Int.natCast_dvd_natCast.mpr hpN)
      exact hpZ.dvd_of_dvd_pow this
    obtain ⟨R1, rfl⟩ := hpR
    have hNeq : (N : ℤ) = p * (m1 - p * R1 ^ 2) := by
      rw [hNR, hm1]
      ring
    have hpA : (p : ℤ) ∣ A := by
      have : (p : ℤ) ∣ A ^ 2 := by
        have e : A ^ 2 = 2 * q * N - m * y ^ 2 := by linarith
        rw [e, hNeq, hm1]
        exact ⟨2 * q * (m1 - p * R1 ^ 2) - m1 * y ^ 2, by ring⟩
      exact hpZ.dvd_of_dvd_pow this
    obtain ⟨A1, rfl⟩ := hpA
    have hred : 2 * q * (m1 - p * R1 ^ 2) = p * A1 ^ 2 + m1 * y ^ 2 := by
      have : (p : ℤ) * (2 * q * (m1 - p * R1 ^ 2)) = p * (p * A1 ^ 2 + m1 * y ^ 2) := by
        rw [hNeq, hm1] at hNA
        linear_combination hNA
      exact mul_left_cancel₀ hp0 this
    -- reduce mod p
    have hz : ((2 * q * (m1 - p * R1 ^ 2) : ℤ) : ZMod p) = ((p * A1 ^ 2 + m1 * y ^ 2 : ℤ) : ZMod p) := by
      rw [hred]
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, sub_zero, zero_add] at hz
    have hm10 : (m1 : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2q : (2 * q : ZMod p) = -1 := by
      have : ((2 * q + 1 : ℤ) : ZMod p) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans ⟨m1, hm1⟩ hdiv
      push_cast at this
      linear_combination this
    apply hneg1
    refine ⟨(y : ZMod p), ?_⟩
    have : (m1 : ZMod p) * (2 * q) = (m1 : ZMod p) * (y * y) := by
      linear_combination hz
    have := mul_left_cancel₀ hm10 this
    rw [← h2q, this]
  · -- p ∤ m: −m is not a square mod p, then descend
    apply even_padicValNat_of_eq p q m hpq _ N A y hNA
    rintro ⟨s, hs⟩
    have hR2 : (R : ZMod p) ^ 2 = m := by
      have : ((N : ℤ) : ZMod p) = ((m - R ^ 2 : ℤ) : ZMod p) := by rw [hNR]
      rw [hNp] at this
      push_cast at this
      linear_combination this
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro h0
      apply hpm
      have : ((m : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
    have hR0 : (R : ZMod p) ≠ 0 := by
      intro h0
      apply hm0
      rw [← hR2, h0]
      ring
    apply hneg1
    refine ⟨s / R, ?_⟩
    push_cast at hs
    field_simp
    linear_combination hs - hR2

end ThreeSquares
