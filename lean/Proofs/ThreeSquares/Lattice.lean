import Proofs.ThreeSquares.Minkowski

/-!
# The lattice step of Ankeny's proof

Given `m, q > 0` and integers `b, h` with `b² + m = 4qh` and `m ∣ 2q + 1`, there are integers
`x, y, z` with

  (2qx + by + mz)² + 2qx² + 2bxy + 2hy² = m.

Proof: the integer quadratic form `F` on the left is `‖M v‖²` for a real matrix `M` with
`det M = m √m`. Minkowski gives `v ≠ 0` with `0 < F(v) < 2m`, and `m ∣ F(v)`, so `F(v) = m`.
-/

namespace ThreeSquares

theorem exists_lattice_point (m q : ℕ) (b h : ℤ) (hm : 0 < m) (hq : 0 < q)
    (hbh : b ^ 2 + m = 4 * q * h) (hdiv : (m : ℤ) ∣ 2 * q + 1) :
    ∃ x y z : ℤ, (2 * q * x + b * y + m * z) ^ 2 + (2 * q * x ^ 2 + 2 * b * x * y + 2 * h * y ^ 2)
      = m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set s := Real.sqrt (2 * q) with hs_def
  set t := Real.sqrt (m / (2 * q)) with ht_def
  have hs2 : s ^ 2 = 2 * q := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = m / (2 * q) := Real.sq_sqrt (by positivity)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hst : s * t = Real.sqrt m := by
    rw [hs_def, ht_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![2 * q, b, m; s, b / s, 0; 0, t, 0]
  have hdet : A.det = m * Real.sqrt m := by
    rw [Matrix.det_fin_three]
    simp [A]
    rw [← hst]
    ring
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < A.det := by rw [hdet]; positivity
  -- radius r = √(2m)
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
  set R : ℤ := 2 * q * x + b * y + m * z
  set F : ℤ := R ^ 2 + (2 * q * x ^ 2 + 2 * b * x * y + 2 * h * y ^ 2) with hF_def
  -- the real sum of squares is the integer form F
  have hbhR : (b : ℝ) ^ 2 + m = 4 * q * h := by exact_mod_cast hbh
  have hval : ∑ i, (Matrix.toLin' A (fun j => (v j : ℝ)) i) ^ 2 = (F : ℝ) := by
    simp only [Matrix.toLin'_apply, Fin.sum_univ_three]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, F, R, x, y, z]
    have e1 : ((s * (v 0 : ℝ) + b / s * (v 1 : ℝ)) ^ 2) =
        s ^ 2 * (v 0 : ℝ) ^ 2 + 2 * b * (v 0) * (v 1) + b ^ 2 * (v 1 : ℝ) ^ 2 / s ^ 2 := by
      field_simp
      ring
    have e2 : (t * (v 1 : ℝ)) ^ 2 = t ^ 2 * (v 1 : ℝ) ^ 2 := by ring
    rw [e1, e2, hs2, ht2]
    have hh : (h : ℝ) = ((b : ℝ) ^ 2 + m) / (4 * q) := by
      rw [hbhR]; field_simp
    rw [hh]
    field_simp
    ring
  have hFlt : F < 2 * m := by
    have : (F : ℝ) < 2 * m := by rw [← hval, ← hr2]; exact hsum
    exact_mod_cast this
  -- 2q·F as a sum of squares
  have hkey : 2 * q * F = 2 * q * R ^ 2 + (2 * q * x + b * y) ^ 2 + m * y ^ 2 := by
    have : (m : ℤ) = 4 * q * h - b ^ 2 := by linarith
    rw [hF_def, this]
    ring
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hFnn : 0 ≤ F := by
    have : 0 ≤ 2 * q * F := by rw [hkey]; positivity
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0 : ℤ) < 2 * q)
  have hFne : F ≠ 0 := by
    intro hF0
    have h0 : 2 * q * R ^ 2 + (2 * q * x + b * y) ^ 2 + m * y ^ 2 = 0 := by
      rw [← hkey, hF0, mul_zero]
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R, sq_nonneg (2 * q * x + b * y), sq_nonneg y]
    have hA2 : (2 * q * x + b * y) ^ 2 = 0 := by
      nlinarith [sq_nonneg R, sq_nonneg (2 * q * x + b * y), sq_nonneg y]
    have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg R, sq_nonneg (2 * q * x + b * y), sq_nonneg y]
    have hy : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hy2
    have hA : 2 * q * x + b * y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hA2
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
  -- m divides F
  obtain ⟨k, hk⟩ := hdiv
  have hdvd2 : (m : ℤ) ∣ 2 * q * F := by
    refine ⟨k * (2 * q * x + b * y) ^ 2 + 4 * q * (2 * q * x + b * y) * z + 2 * q * m * z ^ 2
      + y ^ 2, ?_⟩
    have e : (2 * q + 1 : ℤ) * (2 * q * x + b * y) ^ 2 = m * k * (2 * q * x + b * y) ^ 2 := by
      rw [hk]
    rw [hkey]
    simp only [R]
    linear_combination e
  have hcop : IsCoprime (m : ℤ) (2 * q) := ⟨k, -1, by linarith⟩
  have hdvd : (m : ℤ) ∣ F := hcop.dvd_of_dvd_mul_left hdvd2
  have hFm : F = m := by
    obtain ⟨c, hc⟩ := hdvd
    have hFpos : 0 < F := lt_of_le_of_ne hFnn (Ne.symm hFne)
    have hc1 : 0 < c := pos_of_mul_pos_right (hc ▸ hFpos) hm'.le
    have hc2 : c < 2 := lt_of_mul_lt_mul_left (by rw [← hc]; linarith) hm'.le
    have hc' : c = 1 := by omega
    rw [hc, hc', mul_one]
  exact ⟨x, y, z, hFm⟩

end ThreeSquares
