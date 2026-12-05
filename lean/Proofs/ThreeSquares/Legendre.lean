import Proofs.ThreeSquares.Main

/-!
# Legendre's three-square theorem

`m` is a sum of three squares unless `m = 4^e (8l + 7)`.

The case `m ≡ 3 (mod 8)` is `three_sq_of_mod_eight` (Ankeny's proof with the auxiliary
coefficient `2q`). Here the same argument is run with coefficient `a = q` for squarefree
`m ≡ 1, 2 (mod 4)`:

1. Dirichlet: a prime `q ≡ 1 (mod 4)` with `m ∣ q + 1` and `−m` a square mod `q`
   (for even `m = 2m'` the class of `q` mod 8 is chosen to fix `(2/q)`).
2. `b² + m = q·c`; Minkowski gives `(qx+by+mz)² + (qx²+2bxy+cy²) = m`.
3. `N = qx² + 2bxy + cy²` satisfies `q N = (qx+by)² + m y²` and `N = m − R²`, so every prime
   `p ≡ 3 (mod 4)` divides `N` to an even power; `N` is a sum of two squares.
-/

open NumberTheorySymbols

namespace ThreeSquares

/-- General lattice step: `b² + m = a c`, `m ∣ a + 1`. -/
theorem exists_lattice_point_gen (m a : ℕ) (b c : ℤ) (hm : 0 < m) (ha : 0 < a)
    (hbc : b ^ 2 + m = a * c) (hdiv : (m : ℤ) ∣ a + 1) :
    ∃ x y z : ℤ, (a * x + b * y + m * z) ^ 2 + (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) = m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  set s := Real.sqrt a with hs_def
  set t := Real.sqrt (m / a) with ht_def
  have hs2 : s ^ 2 = a := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = m / a := Real.sq_sqrt (by positivity)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hst : s * t = Real.sqrt m := by
    rw [hs_def, ht_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![(a : ℝ), b, m; s, b / s, 0; 0, t, 0]
  have hdet : A.det = m * Real.sqrt m := by
    rw [Matrix.det_fin_three]
    simp [A]
    rw [← hst]
    ring
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < A.det := by rw [hdet]; positivity
  set r := Real.sqrt (2 * m) with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hr_eq : r = Real.sqrt 2 * Real.sqrt m := by
    rw [hr_def, Real.sqrt_mul (by norm_num)]
  have hsqm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hmR.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2gt : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbound : 8 * |LinearMap.det (Matrix.toLin' A)| < r ^ 3 * (Real.pi * 4 / 3) := by
    rw [LinearMap.det_toLin', abs_of_pos hdetpos, hdet, hr_eq]
    have hpi := Real.pi_gt_three
    have hu : 0 < (m : ℝ) * Real.sqrt m := by positivity
    have e : (Real.sqrt 2 * Real.sqrt m) ^ 3 = 2 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt m) := by
      have : (Real.sqrt 2 * Real.sqrt m) ^ 3 =
          Real.sqrt 2 ^ 2 * Real.sqrt 2 * (Real.sqrt m ^ 2 * Real.sqrt m) := by ring
      rw [this, hsq2, hsqm2]
    rw [e]
    have h3 : 3 < Real.pi * Real.sqrt 2 := by nlinarith
    nlinarith
  obtain ⟨v, hv0, hsum⟩ := exists_int_vec_sum_sq_lt (Matrix.toLin' A)
    (by rw [LinearMap.det_toLin']; exact hdetpos.ne') hr hbound
  set x := v 0
  set y := v 1
  set z := v 2
  set R : ℤ := a * x + b * y + m * z
  set F : ℤ := R ^ 2 + (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) with hF_def
  have hbcR : (b : ℝ) ^ 2 + m = a * c := by exact_mod_cast hbc
  have hval : ∑ i, (Matrix.toLin' A (fun j => (v j : ℝ)) i) ^ 2 = (F : ℝ) := by
    simp only [Matrix.toLin'_apply, Fin.sum_univ_three]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, F, R, x, y, z]
    have e1 : ((s * (v 0 : ℝ) + b / s * (v 1 : ℝ)) ^ 2) =
        s ^ 2 * (v 0 : ℝ) ^ 2 + 2 * b * (v 0) * (v 1) + b ^ 2 * (v 1 : ℝ) ^ 2 / s ^ 2 := by
      field_simp
      ring
    have e2 : (t * (v 1 : ℝ)) ^ 2 = t ^ 2 * (v 1 : ℝ) ^ 2 := by ring
    rw [e1, e2, hs2, ht2]
    have hh : (c : ℝ) = ((b : ℝ) ^ 2 + m) / a := by
      rw [hbcR]; field_simp
    rw [hh]
    field_simp
    ring
  have hFlt : F < 2 * m := by
    have : (F : ℝ) < 2 * m := by rw [← hval, ← hr2]; exact hsum
    exact_mod_cast this
  have hkey : a * F = a * R ^ 2 + (a * x + b * y) ^ 2 + m * y ^ 2 := by
    have : (m : ℤ) = a * c - b ^ 2 := by linarith
    rw [hF_def, this]
    ring
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hFnn : 0 ≤ F := by
    have : 0 ≤ a * F := by rw [hkey]; positivity
    exact nonneg_of_mul_nonneg_right (by linarith) ha'
  have hFne : F ≠ 0 := by
    intro hF0
    have h0 : (a : ℤ) * R ^ 2 + (a * x + b * y) ^ 2 + m * y ^ 2 = 0 := by
      rw [← hkey, hF0, mul_zero]
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R, sq_nonneg (a * x + b * y), sq_nonneg y]
    have hA2 : ((a : ℤ) * x + b * y) ^ 2 = 0 := by
      nlinarith [sq_nonneg R, sq_nonneg ((a : ℤ) * x + b * y), sq_nonneg y]
    have hy2 : y ^ 2 = 0 := by
      nlinarith [sq_nonneg R, sq_nonneg ((a : ℤ) * x + b * y), sq_nonneg y]
    have hy : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hy2
    have hA : (a : ℤ) * x + b * y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hA2
    have hR : R = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hR2
    have hx : x = 0 := by
      rw [hy, mul_zero, add_zero] at hA
      rcases mul_eq_zero.mp hA with h1 | h1
      · omega
      · exact h1
    have hz : z = 0 := by
      have : (m : ℤ) * z = 0 := by simpa [R, hx, hy] using hR
      rcases mul_eq_zero.mp this with h1 | h1
      · omega
      · exact h1
    apply hv0
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨k, hk⟩ := hdiv
  have hdvd2 : (m : ℤ) ∣ a * F := by
    refine ⟨k * (a * x + b * y) ^ 2 + 2 * a * (a * x + b * y) * z + a * m * z ^ 2
      + y ^ 2, ?_⟩
    have e : ((a : ℤ) + 1) * (a * x + b * y) ^ 2 = m * k * (a * x + b * y) ^ 2 := by
      rw [hk]
    rw [hkey]
    simp only [R]
    linear_combination e
  have hcop : IsCoprime (m : ℤ) a := ⟨k, -1, by linarith⟩
  have hdvd : (m : ℤ) ∣ F := hcop.dvd_of_dvd_mul_left hdvd2
  have hFm : F = m := by
    obtain ⟨c', hc⟩ := hdvd
    have hFpos : 0 < F := lt_of_le_of_ne hFnn (Ne.symm hFne)
    have hc1 : 0 < c' := pos_of_mul_pos_right (hc ▸ hFpos) hm'.le
    have hc2 : c' < 2 := lt_of_mul_lt_mul_left (by rw [← hc]; linarith) hm'.le
    have hc' : c' = 1 := by omega
    rw [hc, hc', mul_one]
  exact ⟨x, y, z, hFm⟩

/-- Descent with a general coefficient `a`. -/
theorem even_padicValNat_of_eq_gen (p : ℕ) [hp : Fact p.Prime] (a m : ℤ)
    (hpa : ¬ (p : ℤ) ∣ a) (hns : ¬ IsSquare (((-m : ℤ) : ZMod p))) :
    ∀ (N : ℕ) (A y : ℤ), a * (N : ℤ) = A ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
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
  have h1 : a * (N1 : ℤ) = p * (A' ^ 2 + m * y' ^ 2) := by
    have : (p : ℤ) * (a * N1) = p * (p * (A' ^ 2 + m * y' ^ 2)) := by
      push_cast at hN
      linear_combination hN
    exact mul_left_cancel₀ hp0 this
  have hpN1 : p ∣ N1 := by
    have : (p : ℤ) ∣ a * N1 := ⟨_, h1⟩
    rcases hpZ.dvd_or_dvd this with h | h
    · exact absurd h hpa
    · exact Int.natCast_dvd_natCast.mp h
  obtain ⟨N2, rfl⟩ := hpN1
  have h2 : a * (N2 : ℤ) = A' ^ 2 + m * y' ^ 2 := by
    have : (p : ℤ) * (a * N2) = p * (A' ^ 2 + m * y' ^ 2) := by
      push_cast at h1
      linear_combination h1
    exact mul_left_cancel₀ hp0 this
  have hN2 : N2 ≠ 0 := by
    rintro rfl
    simp at hN0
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
  have hpos1 : 0 < p * N2 := Nat.mul_pos hp.out.pos hN2p
  have hpos2 : 0 < p * (p * N2) := Nat.mul_pos hp.out.pos hpos1
  rw [multiplicity_mul hpP (Nat.finiteMultiplicity_iff.mpr ⟨hp1, hpos2⟩),
    multiplicity_mul hpP (Nat.finiteMultiplicity_iff.mpr ⟨hp1, hpos1⟩),
    Nat.Prime.multiplicity_self]
  exact ⟨k + 1, by omega⟩

/-- Two-squares step with coefficient `a = q`, `q` prime `≡ 1 (mod 4)`, `m ∣ q + 1`. -/
theorem sum_two_sq_gen (m q : ℕ) (hm : Squarefree m) (hq : q.Prime) (hq4 : q % 4 = 1)
    (hdiv : (m : ℤ) ∣ q + 1) (N : ℕ) (R A y : ℤ) (hNR : (N : ℤ) = m - R ^ 2)
    (hNA : q * (N : ℤ) = A ^ 2 + m * y ^ 2) : ∃ c d : ℕ, N = c ^ 2 + d ^ 2 := by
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
  have hpq : ¬ (p : ℤ) ∣ q := by
    intro h
    have : p ∣ q := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp this
    omega
  have hNp : ((N : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hpN
  by_cases hpm : (p : ℤ) ∣ m
  · exfalso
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
        have e : A ^ 2 = q * N - m * y ^ 2 := by linarith
        rw [e, hNeq, hm1]
        exact ⟨q * (m1 - p * R1 ^ 2) - m1 * y ^ 2, by ring⟩
      exact hpZ.dvd_of_dvd_pow this
    obtain ⟨A1, rfl⟩ := hpA
    have hred : q * (m1 - p * R1 ^ 2) = p * A1 ^ 2 + m1 * y ^ 2 := by
      have : (p : ℤ) * (q * (m1 - p * R1 ^ 2)) = p * (p * A1 ^ 2 + m1 * y ^ 2) := by
        rw [hNeq, hm1] at hNA
        linear_combination hNA
      exact mul_left_cancel₀ hp0 this
    have hz : ((q * (m1 - p * R1 ^ 2) : ℤ) : ZMod p) = ((p * A1 ^ 2 + m1 * y ^ 2 : ℤ) : ZMod p) := by
      rw [hred]
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, sub_zero, zero_add] at hz
    have hm10 : (m1 : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2q : (q : ZMod p) = -1 := by
      have : ((q + 1 : ℤ) : ZMod p) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_trans ⟨m1, hm1⟩ hdiv
      push_cast at this
      linear_combination this
    apply hneg1
    refine ⟨(y : ZMod p), ?_⟩
    have : (m1 : ZMod p) * q = (m1 : ZMod p) * (y * y) := by
      linear_combination hz
    have := mul_left_cancel₀ hm10 this
    rw [← h2q, this]
  · apply even_padicValNat_of_eq_gen p q m hpq _ N A y hNA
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

/-- From the auxiliary prime to three squares (squarefree `m`). -/
theorem three_sq_of_aux (m q : ℕ) (hm0 : 0 < m) (hsf : Squarefree m) (hq : q.Prime)
    (hq4 : q % 4 = 1) (hdiv : (m : ℤ) ∣ q + 1) (b c : ℤ) (hbc : b ^ 2 + m = q * c) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m := by
  obtain ⟨x, y, z, hxyz⟩ := exists_lattice_point_gen m q b c hm0 hq.pos hbc hdiv
  set R : ℤ := q * x + b * y + m * z
  set Nz : ℤ := q * x ^ 2 + 2 * b * x * y + c * y ^ 2 with hNz
  have hNA : q * Nz = (q * x + b * y) ^ 2 + m * y ^ 2 := by
    have : (m : ℤ) = q * c - b ^ 2 := by linarith
    rw [hNz, this]
    ring
  have hNnn : 0 ≤ Nz := by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have : 0 ≤ q * Nz := by rw [hNA]; positivity
    exact nonneg_of_mul_nonneg_right (by linarith) hq'
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hNnn
  obtain ⟨c', d, hcd⟩ := sum_two_sq_gen m q hsf hq hq4 hdiv N R (q * x + b * y) y
    (by rw [← hN]; linarith) (by rw [← hN]; exact hNA)
  refine ⟨R.natAbs, c', d, ?_⟩
  have : ((R.natAbs ^ 2 + c' ^ 2 + d ^ 2 : ℕ) : ℤ) = m := by
    push_cast
    rw [sq_abs]
    have hcdZ : ((c' : ℤ) ^ 2 + (d : ℤ) ^ 2) = Nz := by
      rw [hN, hcd]
      push_cast
      ring
    linarith
  exact_mod_cast this

/-- If `−m` is a square mod the prime `q` (and `q ∤ m`), there are `b, c` with `b² + m = q c`. -/
lemma exists_bc (m q : ℕ) (hq : q.Prime) (hqm : m < q) (hJ : J(-(m : ℤ) | q) = 1) :
    ∃ b c : ℤ, b ^ 2 + m = q * c := by
  have : Fact q.Prime := ⟨hq⟩
  have hm0 : ((-(m : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    intro h
    have h' : q ∣ m := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hJ
      rw [jacobiSym.zero_left hq.one_lt] at hJ
      exact absurd hJ (by norm_num)
    · have := Nat.le_of_dvd h0 h'
      omega
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := by
    rw [← legendreSym.eq_one_iff q hm0, jacobiSym.legendreSym.to_jacobiSym]
    exact hJ
  obtain ⟨r, hr⟩ := hsq
  have hqdvd : (q : ℤ) ∣ (r.val : ℤ) ^ 2 + m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hr ⊢
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    linear_combination -hr
  obtain ⟨c, hc⟩ := hqdvd
  exact ⟨r.val, c, hc⟩

/-- Squarefree `m ≡ 1 (mod 4)`. -/
theorem three_sq_sf_one (m : ℕ) (hm4 : m % 4 = 1) (hsf : Squarefree m) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m := by
  obtain ⟨j, hj⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  set c := 2 * m - 1 with hc
  have hcj : c = 8 * j + 1 := by omega
  have hcop : Nat.Coprime c (4 * m) := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨c, -(4 * j), ?_⟩
    rw [hcj, hj]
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
  have hdiv : (m : ℤ) ∣ q + 1 := by
    have e : (q + 1 : ℤ) = 2 * m - ((c : ℤ) - q) := by
      have : ((c : ℕ) : ℤ) = 2 * m - 1 := by rw [hc]; push_cast [show 1 ≤ 2 * m by omega]; ring
      linarith
    rw [e]
    exact dvd_sub (dvd_mul_left _ _) hmd
  have hmodd : Odd m := by rw [Nat.odd_iff]; omega
  have hJqm : J((q : ℤ) | m) = 1 := by
    have h1 : J((q : ℤ) | m) = J(-1 | m) := by
      apply jacobiSym.mod_left'
      show _ ≡ _ [ZMOD _]
      rw [Int.modEq_iff_dvd]
      have : (-1 : ℤ) - (q : ℤ) = -(q + 1) := by ring
      rw [this]
      exact dvd_neg.mpr hdiv
    rw [h1, jacobiSym.at_neg_one hmodd, ZMod.χ₄_nat_eq_if_mod_four]
    simp [show m % 2 = 1 by omega, hm4]
  have hJ : J(-(m : ℤ) | q) = 1 := by
    rw [show -(m : ℤ) = -1 * m by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (by rw [Nat.odd_iff]; omega), ZMod.χ₄_nat_eq_if_mod_four,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hmodd, hJqm]
    simp [show q % 2 = 1 by omega, hq4]
  obtain ⟨b, c', hbc⟩ := exists_bc m q hq hqm hJ
  exact three_sq_of_aux m q (by omega) hsf hq hq4 hdiv b c' hbc

/-- Squarefree `m ≡ 2 (mod 4)`. -/
theorem three_sq_sf_two (m : ℕ) (hm4 : m % 4 = 2) (hsf : Squarefree m) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m := by
  obtain ⟨j, hj⟩ : ∃ j, m = 8 * j + 2 ∨ m = 8 * j + 6 := ⟨m / 8, by omega⟩
  set m' := m / 2 with hm'
  have hmm' : m = 2 * m' := by omega
  obtain ⟨i, hi⟩ : ∃ i, m' = 2 * i + 1 := ⟨m' / 2, by omega⟩
  set c := m - 1 with hc
  have hci : c = 4 * i + 1 := by omega
  have hcop : Nat.Coprime c (4 * m) := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨c, -(i : ℤ), ?_⟩
    rw [hci, hmm', hi]
    push_cast
    ring
  have : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit (c : ZMod (4 * m)) := by
    have := (ZMod.unitOfCoprime c hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  obtain ⟨q, hqm, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit m
  have hmod : ((4 * m : ℕ) : ℤ) ∣ (c : ℤ) - q :=
    Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff q c (4 * m)).mp hqc)
  have h8 : (8 : ℤ) ∣ (c : ℤ) - q := dvd_trans ⟨m', by push_cast; rw [hmm']; push_cast; ring⟩ hmod
  have hmd : (m : ℤ) ∣ (c : ℤ) - q := dvd_trans ⟨4, by push_cast; ring⟩ hmod
  have hm'd : (m' : ℤ) ∣ (c : ℤ) - q := dvd_trans ⟨2, by rw [hmm']; push_cast; ring⟩ hmd
  have hq8 : q % 8 = c % 8 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hdiv : (m : ℤ) ∣ q + 1 := by
    have e : (q + 1 : ℤ) = m - ((c : ℤ) - q) := by
      have : ((c : ℕ) : ℤ) = m - 1 := by rw [hc]; push_cast [show 1 ≤ m by omega]; ring
      linarith
    rw [e]
    exact dvd_sub (dvd_refl _) hmd
  have hm'odd : Odd m' := ⟨i, hi⟩
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hJqm : J((q : ℤ) | m') = J(-1 | m') := by
    apply jacobiSym.mod_left'
    show _ ≡ _ [ZMOD _]
    rw [Int.modEq_iff_dvd]
    have : (-1 : ℤ) - (q : ℤ) = -(q - c) - (c + 1) := by ring
    rw [this]
    refine dvd_sub (dvd_neg.mpr ?_) ?_
    · have := dvd_neg.mpr hm'd
      simpa using this
    · refine ⟨2, ?_⟩
      have : ((c : ℕ) : ℤ) = 2 * m' - 1 := by
        rw [hc, hmm']; push_cast [show 1 ≤ 2 * m' by omega]; ring
      rw [this]; ring
  have hJ : J(-(m : ℤ) | q) = 1 := by
    rw [hmm', show -((2 * m' : ℕ) : ℤ) = -1 * (2 * m') by push_cast; ring, jacobiSym.mul_left,
      jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, jacobiSym.at_two hqodd,
      ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd, hJqm,
      jacobiSym.at_neg_one hm'odd, ZMod.χ₄_nat_eq_if_mod_four]
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : q % 8 = 1 := by omega
      simp [show q % 2 = 1 by omega, hq4, this, show m' % 2 = 1 by omega,
        show m' % 4 = 1 by omega]
    · have : q % 8 = 5 := by omega
      simp [show q % 2 = 1 by omega, hq4, this, show m' % 2 = 1 by omega,
        show m' % 4 = 3 by omega]
  obtain ⟨b, c', hbc⟩ := exists_bc m q hq hqm hJ
  exact three_sq_of_aux m q (by omega) hsf hq hq4 hdiv b c' hbc

/-- Every squarefree `m` with `m % 8 ≠ 7` is a sum of three squares. -/
theorem three_sq_of_squarefree_gen (m : ℕ) (h7 : m % 8 ≠ 7) (hsf : Squarefree m) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · exact ⟨0, 0, 0, by simp [h0]⟩
  have h4 : m % 4 ≠ 0 := by
    intro h
    have : 2 * 2 ∣ m := by omega
    have := hsf 2 this
    norm_num at this
  have : m % 8 = 1 ∨ m % 8 = 5 ∨ m % 8 = 2 ∨ m % 8 = 6 ∨ m % 8 = 3 := by omega
  rcases this with h | h | h | h | h
  · exact three_sq_sf_one m (by omega) hsf
  · exact three_sq_sf_one m (by omega) hsf
  · exact three_sq_sf_two m (by omega) hsf
  · exact three_sq_sf_two m (by omega) hsf
  · exact three_sq_of_squarefree m h hsf

/-- Every `m` with `m % 4 ≠ 0` and `m % 8 ≠ 7` is a sum of three squares. -/
theorem three_sq_of_mod (n : ℕ) (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  obtain ⟨d, m, hdm, hsf⟩ := exists_sq_mul_squarefree n
  have hd : d % 2 = 1 := by
    by_contra hd
    have : 2 ∣ d := by omega
    have : 4 ∣ n := by
      rw [← hdm]
      exact dvd_mul_of_dvd_left (by obtain ⟨k, rfl⟩ := this; exact ⟨k ^ 2, by ring⟩) _
    omega
  have hd8 := sq_mod_eight_of_odd d hd
  have hm8 : m % 8 = n % 8 := by
    have : n % 8 = (d ^ 2 % 8) * (m % 8) % 8 := by rw [← hdm, Nat.mul_mod]
    rw [hd8, one_mul, Nat.mod_mod] at this
    exact this.symm
  obtain ⟨a, b, c, habc⟩ := three_sq_of_squarefree_gen m (by omega) hsf
  exact ⟨d * a, d * b, d * c, by rw [← hdm, ← habc]; ring⟩

/-- **Legendre's three-square theorem** (sufficiency). -/
theorem legendre (n : ℕ) (h : ∀ e l : ℕ, n ≠ 4 ^ e * (8 * l + 7)) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact ⟨0, 0, 0, by simp [h0]⟩
  by_cases h4 : n % 4 = 0
  · obtain ⟨k, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero h4
    obtain ⟨a, b, c, habc⟩ := ih k (by omega) (fun e l hk => h (e + 1) l (by rw [hk]; ring))
    exact ⟨2 * a, 2 * b, 2 * c, by rw [← habc]; ring⟩
  · have h7 : n % 8 ≠ 7 := by
      intro h7
      exact h 0 (n / 8) (by omega)
    exact three_sq_of_mod n h4 h7

end ThreeSquares

#print axioms ThreeSquares.legendre
