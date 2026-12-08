import Proofs.Uniform.NaturalBoxWithFinite

namespace Tetrahedral.CoverageBandGlue

open Simplex

/-- This is the remaining obligation for converting the C++ ledger into a Lean theorem. -/
def BandCoverage : Prop :=
  ∀ k n : ℕ, 26 ≤ k → 8 ^ k ≤ n → n < 8 ^ (k + 1) → SumOfAtMost 3 7 n

theorem finite_overlap : (8 : ℕ) ^ 26 ≤ 600034713267865034226469569 := by
  norm_num

theorem band_of_ge (n : ℕ) (hn : 8 ^ 26 ≤ n) :
    ∃ k : ℕ, 26 ≤ k ∧ 8 ^ k ≤ n ∧ n < 8 ^ (k + 1) := by
  have hex : ∃ t : ℕ, n < 8 ^ t := ⟨n, Nat.lt_pow_self (by norm_num)⟩
  let t := Nat.find hex
  have ht : n < 8 ^ t := Nat.find_spec hex
  have ht27 : 27 ≤ t := by
    by_contra hh
    have hu : 8 ^ t ≤ 8 ^ 26 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmin := Nat.find_min hex (show t - 1 < t by omega)
  have heq : t - 1 + 1 = t := by omega
  refine ⟨t - 1, by omega, by omega, ?_⟩
  rwa [heq]

/-- The compiler-checked finite proof overlaps the start of the computational tail. -/
theorem seven_all_of_verified_bands (h : BandCoverage) :
    ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hn : 8 ^ 26 ≤ n
  · obtain ⟨k, hk, hl, hu⟩ := band_of_ge n hn
    exact h k n hk hl hu
  · exact NaturalBox.FiniteProof.seven_upto_B n (by have := finite_overlap; omega)

#print axioms NaturalBox.FiniteProof.seven_upto_B
#print axioms seven_all_of_verified_bands

end Tetrahedral.CoverageBandGlue
