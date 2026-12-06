import Proofs.Uniform.SixScales

/-!
# Prime quotients exclude three equal centres

SixScale target `r = D·s` with `s` prime, `375D²/2 < s < 375D²`.  Three equal centres `H` would give
`r = H³ − H + H(x² + y² + z²)`, `|x|,|y|,|z| ≤ H`, so `H ∣ D·s`: either `H ∣ D` (then `r ≤ 4H³ ≤ 4D³`, too small) or
`s ∣ H` (then `r ≥ H³ − H ≥ s³ − s > D·s`).  For mixed centres the same identity gives `H ∣ 3Ds`
(`mixed_scale_dvd`): at a prime quotient any feasible `H < s` divides `3D`.
-/

namespace Tetrahedral

theorem no_equal_centres_prime (D s H : ℕ) (hD : 1 ≤ D) (hs : s.Prime) (hlo : 375 * D ^ 2 < 2 * s)
    (hhi : s < 375 * D ^ 2) (x y z : ℤ) (hx : x ^ 2 ≤ (H : ℤ) ^ 2) (hy : y ^ 2 ≤ (H : ℤ) ^ 2)
    (hz : z ^ 2 ≤ (H : ℤ) ^ 2) : (D * s : ℤ) ≠ (H : ℤ) ^ 3 - H + H * (x ^ 2 + y ^ 2 + z ^ 2) := by
  intro he
  have hDz : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast hs.two_le
  have hloz : (375 : ℤ) * D ^ 2 < 2 * s := by exact_mod_cast hlo
  have hsx : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos H with h0 | hH
  · subst h0; simp at he; rcases he with e | e <;> omega
  -- H ∣ D·s
  have hK : (0 : ℤ) ≤ (H : ℤ) ^ 2 - 1 + (x ^ 2 + y ^ 2 + z ^ 2) := by
    have : (1 : ℤ) ≤ H := by exact_mod_cast hH
    nlinarith
  obtain ⟨K, hKz⟩ : ∃ K : ℕ, (K : ℤ) = (H : ℤ) ^ 2 - 1 + (x ^ 2 + y ^ 2 + z ^ 2) := ⟨_, Int.toNat_of_nonneg hK⟩
  have hDs : D * s = H * K := by
    have : (D * s : ℤ) = H * K := by rw [hKz, he]; ring
    exact_mod_cast this
  have hdvd : H ∣ D * s := ⟨K, hDs⟩
  rcases (Nat.coprime_or_dvd_of_prime hs H) with hc | hsH
  · -- H ∣ D
    have hHD : H ∣ D := (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hc) hdvd)
    have hle : H ≤ D := Nat.le_of_dvd (by omega) hHD
    have hlez : (H : ℤ) ≤ D := by exact_mod_cast hle
    have hH0 : (0 : ℤ) ≤ H := by positivity
    have h4 : (D * s : ℤ) ≤ 4 * (D : ℤ) ^ 3 := by
      rw [he]; nlinarith [pow_le_pow_left₀ hH0 hlez 3, pow_le_pow_left₀ hH0 hlez 2, mul_le_mul_of_nonneg_left hlez hH0]
    nlinarith
  · -- s ∣ H
    have hle : s ≤ H := Nat.le_of_dvd hH hsH
    have hlez : (s : ℤ) ≤ H := by exact_mod_cast hle
    have hge : (s : ℤ) ^ 3 - s ≤ (H : ℤ) ^ 3 - H := by
      have hs0 : (0 : ℤ) ≤ s := by positivity
      nlinarith [mul_le_mul hlez hlez hs0 (by linarith), sq_nonneg ((H : ℤ) - s)]
    have h2 : (H : ℤ) ^ 3 - H ≤ D * s := by rw [he]; nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ H) hsx]
    have h3 : (s : ℤ) * ((s : ℤ) ^ 2 - 1 - D) ≤ 0 := by nlinarith
    have h4 : (s : ℤ) ^ 2 - 1 - D ≤ 0 := by
      by_contra hc
      have : 0 < (s : ℤ) * ((s : ℤ) ^ 2 - 1 - D) := mul_pos (by linarith) (by linarith)
      linarith
    nlinarith

/-- For mixed centres `c₁H, c₂H, c₃H`: `3·r = Σcᵢ³H³ − ΣcᵢH + 3H·m` forces `H ∣ 3r`. -/
theorem mixed_scale_dvd (r H S3 S1 m : ℤ) (h : 3 * r = S3 * H ^ 3 - S1 * H + 3 * H * m) : H ∣ 3 * r :=
  ⟨S3 * H ^ 2 - S1 + 3 * m, by rw [h]; ring⟩

end Tetrahedral

#print axioms Tetrahedral.no_equal_centres_prime
