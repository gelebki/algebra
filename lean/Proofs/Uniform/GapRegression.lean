import Proofs.Uniform.Centres

/-!
# Regression: a SixScale target in the prime-quotient gap

`D = 64·2^21 = 2^27`, `s = 4736296452047034337` (prime; sympy), `s/D² ≈ 262.92 ∈ (234, 282.4)`, `r = D·s`.
No proved rule fires at any scale `H ∣ 3D` (gap.py); the centres `(2D, 5D, 8D)` (`H = D`) carry
`m = 863200772508407782 ≈ 47.9·H²`, `m ≡ 6 (mod 8)`, far beyond the proved `(2,5,8)` rule (`m ≡ 7 mod 8`, cap 8),
with the bounded witness `m = 2X² + 5Y² + 8Z²`, `X = 161069755`, `Y = 402818530`, `Z = 102`.
-/

namespace Tetrahedral

open Simplex

theorem gap_regression_258 : SumOfAtMost 3 6 635694948928213897850126336 := by
  refine six_of_centres 635694948928213897850126336 134217728 2 5 8 161069755 402818530 102 ?_ ?_ ?_ ?_ <;> norm_num

end Tetrahedral

#print axioms Tetrahedral.gap_regression_258
