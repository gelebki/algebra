import Proofs.ThreeSquares.Lattice
import Proofs.ThreeSquares.TwoSquares
import Proofs.GaussEureka

/-!
# The three-square theorem for numbers `≡ 3 (mod 8)`, and Gauss's Eureka theorem

Ankeny's proof (1957), specialised to `m ≡ 3 (mod 8)`:

1. Squarefree `m`: Dirichlet gives a prime `q ≡ 1 (mod 4)` with `2q ≡ −1 (mod m)`;
   quadratic reciprocity makes `−m` a square mod `q`, giving `b² + m = 4qh`.
2. Minkowski (`exists_lattice_point`): `m = R² + N` with `2q·N = A² + m y²`.
3. `N` is a sum of two squares (`sum_two_sq`), so `m` is a sum of three squares.
4. General `n ≡ 3 (mod 8)`: write `n = d² m` with `m` squarefree; then `m ≡ 3 (mod 8)`.
-/

open NumberTheorySymbols

namespace ThreeSquares

/-- Step 1: the auxiliary prime `q` and the integers `b, h`. -/
theorem exists_q_b (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ (m : ℤ) ∣ 2 * q + 1 ∧ ∃ b h : ℤ, b ^ 2 + m = 4 * q * h := by
  -- c = (m - 1)/2 satisfies c ≡ 1 (mod 4) and 2c + 1 = m
  set c := (m - 1) / 2 with hc_def
  have h2c : 2 * c + 1 = m := by omega
  have hc4 : c % 4 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, c = 4 * j + 1 := ⟨c / 4, by omega⟩
  have hcop : Nat.Coprime c (4 * m) := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨1 + 8 * j, -j, ?_⟩
    push_cast
    rw [hj, ← h2c, hj]
    push_cast
    ring
  have : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit (c : ZMod (4 * m)) := by
    have := (ZMod.unitOfCoprime c hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  obtain ⟨q, hqm, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit m
  have hmod : ((4 * m : ℕ) : ℤ) ∣ (c : ℤ) - q :=
    Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff q c (4 * m)).mp hqc)
  have h4 : (4 : ℤ) ∣ (c : ℤ) - q := dvd_trans ⟨m, by push_cast; ring⟩ hmod
  have hmd : (m : ℤ) ∣ (c : ℤ) - q := dvd_trans ⟨4, by push_cast; ring⟩ hmod
  have hq4 : q % 4 = 1 := by omega
  have hdiv : (m : ℤ) ∣ 2 * q + 1 := by
    have e : (2 * q + 1 : ℤ) = m - 2 * ((c : ℤ) - q) := by
      have : ((2 * c + 1 : ℕ) : ℤ) = m := by rw [h2c]
      push_cast at this
      linarith
    rw [e]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hmd _)
  refine ⟨q, hq, hq4, hdiv, ?_⟩
  -- quadratic reciprocity: J(-m | q) = 1
  have : Fact q.Prime := ⟨hq⟩
  have hmodd : Odd m := by rw [Nat.odd_iff]; omega
  have hJqm : J((q : ℤ) | m) = 1 := by
    have h1 : J(((2 * q : ℕ) : ℤ) | m) = J(-1 | m) := by
      apply jacobiSym.mod_left'
      have : ((2 * q : ℕ) : ℤ) ≡ -1 [ZMOD m] := by
        rw [Int.modEq_iff_dvd]
        have : (-1 : ℤ) - ((2 * q : ℕ) : ℤ) = -(2 * q + 1) := by push_cast; ring
        rw [this]
        exact dvd_neg.mpr hdiv
      exact this
    rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hmodd] at h1
    have h2 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [Nat.cast_ofNat, jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show m % 2 = 1 by omega, hm8]
    rw [h2, ZMod.χ₄_nat_eq_if_mod_four] at h1
    simp [show m % 2 = 1 by omega, show m % 4 = 3 by omega] at h1
    linarith
  have hJ : J(-(m : ℤ) | q) = 1 := by
    rw [show -(m : ℤ) = -1 * m by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (by rw [Nat.odd_iff]; omega), ZMod.χ₄_nat_eq_if_mod_four,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hmodd, hJqm]
    simp [show q % 2 = 1 by omega, hq4]
  have hm0 : ((-(m : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    intro h
    have : q ∣ m := by exact_mod_cast h
    have := Nat.le_of_dvd (by omega) this
    omega
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := by
    rw [← legendreSym.eq_one_iff q hm0, jacobiSym.legendreSym.to_jacobiSym]
    exact hJ
  obtain ⟨r, hr⟩ := hsq
  -- an odd lift b of r
  have hr' : ∃ b : ℤ, Odd b ∧ (b : ZMod q) = r := by
    rcases Int.even_or_odd (r.val : ℤ) with he | ho
    · refine ⟨r.val + q, ?_, by simp⟩
      exact he.add_odd (by rw [Int.odd_iff]; omega)
    · exact ⟨r.val, ho, by simp⟩
  obtain ⟨b, hbodd, hbr⟩ := hr'
  have hqdvd : (q : ℤ) ∣ b ^ 2 + m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hr ⊢
    rw [hbr]
    linear_combination -hr
  have h4dvd : (4 : ℤ) ∣ b ^ 2 + m := by
    obtain ⟨k, hk⟩ := hbodd
    obtain ⟨i, hi⟩ : ∃ i : ℕ, m = 8 * i + 3 := ⟨m / 8, by omega⟩
    refine ⟨k ^ 2 + k + 2 * i + 1, ?_⟩
    rw [hk, hi]
    push_cast
    ring
  have hcop4 : IsCoprime (4 : ℤ) q := by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, q = 4 * i + 1 := ⟨q / 4, by omega⟩
    refine ⟨-i, 1, ?_⟩
    rw [hi]
    push_cast
    ring
  obtain ⟨h, hh⟩ := hcop4.mul_dvd h4dvd hqdvd
  exact ⟨b, h, by rw [hh]⟩

/-- Steps 2–3: every squarefree `m ≡ 3 (mod 8)` is a sum of three squares. -/
theorem three_sq_of_squarefree (m : ℕ) (hm8 : m % 8 = 3) (hsf : Squarefree m) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m := by
  obtain ⟨q, hq, hq4, hdiv, b, h, hbh⟩ := exists_q_b m hm8
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_lattice_point m q b h (by omega) hq.pos hbh hdiv
  set R : ℤ := 2 * q * x + b * y + m * z
  set Nz : ℤ := 2 * q * x ^ 2 + 2 * b * x * y + 2 * h * y ^ 2 with hNz
  have hNA : 2 * q * Nz = (2 * q * x + b * y) ^ 2 + m * y ^ 2 := by
    have : (m : ℤ) = 4 * q * h - b ^ 2 := by linarith
    rw [hNz, this]
    ring
  have hNnn : 0 ≤ Nz := by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have : 0 ≤ 2 * q * Nz := by rw [hNA]; positivity
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0 : ℤ) < 2 * q)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hNnn
  obtain ⟨c, d, hcd⟩ := sum_two_sq m q hsf hq hq4 hdiv N R (2 * q * x + b * y) y
    (by rw [← hN]; linarith) (by rw [← hN]; exact hNA)
  refine ⟨R.natAbs, c, d, ?_⟩
  have : ((R.natAbs ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = m := by
    push_cast
    rw [sq_abs]
    have hcdZ : ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) = Nz := by
      rw [hN, hcd]
      push_cast
      ring
    linarith
  exact_mod_cast this

lemma sq_mod_eight_of_odd (d : ℕ) (hd : d % 2 = 1) : d ^ 2 % 8 = 1 := by
  have h := Nat.mod_lt d (show 8 > 0 by norm_num)
  have e : d ^ 2 % 8 = (d % 8) ^ 2 % 8 := Nat.pow_mod d 2 8
  have hd8 : d % 8 % 2 = 1 := by omega
  rw [e]
  interval_cases hh : d % 8 <;> simp_all

/-- Step 4: every `n ≡ 3 (mod 8)` is a sum of three squares. -/
theorem three_sq_of_mod_eight (n : ℕ) (hn : n % 8 = 3) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  obtain ⟨d, m, hdm, hsf⟩ := exists_sq_mul_squarefree n
  have hd : d % 2 = 1 := by
    by_contra hd
    have : 2 ∣ d := by omega
    have : 2 ∣ n := by rw [← hdm]; exact dvd_mul_of_dvd_left (dvd_pow this two_ne_zero) _
    omega
  have hd8 := sq_mod_eight_of_odd d hd
  have hm8 : m % 8 = 3 := by
    have : n % 8 = (d ^ 2 % 8) * (m % 8) % 8 := by rw [← hdm, Nat.mul_mod]
    rw [hd8, one_mul, Nat.mod_mod, hn] at this
    exact this.symm
  obtain ⟨a, b, c, habc⟩ := three_sq_of_squarefree m hm8 hsf
  exact ⟨d * a, d * b, d * c, by rw [← hdm, ← habc]; ring⟩

/-- The case needed for Gauss: every `8n + 3` is a sum of three squares. -/
theorem threeSquares83 : GaussEureka.ThreeSquares83 := by
  intro n
  obtain ⟨a, b, c, h⟩ := three_sq_of_mod_eight (8 * n + 3) (by omega)
  exact ⟨a, b, c, h⟩

end ThreeSquares

/-- **Gauss's Eureka theorem** (1796): every natural number is a sum of three triangular
numbers. -/
theorem gauss_eureka : GaussEureka.Eureka :=
  GaussEureka.eureka_of_threeSquares83 ThreeSquares.threeSquares83

#print axioms gauss_eureka
