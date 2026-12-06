import Proofs.Uniform.SixScaleClass
import Proofs.Uniform.Rep122Bound

/-!
# SixScale class lemma with centres `(3D, 6D, 6D)` (i.e. (1,2,2) at `H = 3D`)

`r = D·s`, `s ≡ 1 (mod 3)`: `3r + 5H = 17H³ + 3Hm` with `H = 3D` and `3m = s + 5 − 153D²`.  This scale divides `3D`,
so it is available at prime quotients; it reaches `s/D² ∈ [187.5, 234]`, below the range of `six_class111`.
* `m ≡ 0, 3 (mod 4)`, `m` not `4^e(8l+7)`, `s + 5 ≤ 234D²` (`l122a`, cap `3H²`);
* `m ≡ 2 (mod 24)`, `s + 5 ≤ 207D²` (`rep122_bound`, cap `2H²`).
-/

namespace Tetrahedral

open Simplex

theorem six_class122 (D s : ℕ) (h3 : s % 3 = 1) (hlo : 153 * D ^ 2 ≤ s + 5)
    (hcase : (((s + 5) / 3 - 51 * D ^ 2) % 4 = 0 ∨ ((s + 5) / 3 - 51 * D ^ 2) % 4 = 3) ∧
        NotExc ((s + 5) / 3 - 51 * D ^ 2) ∧ s + 5 ≤ 234 * D ^ 2 ∨
      ((s + 5) / 3 - 51 * D ^ 2) % 24 = 2 ∧ s + 5 ≤ 207 * D ^ 2) :
    SumOfAtMost 3 6 (D * s) := by
  set m := (s + 5) / 3 - 51 * D ^ 2 with hm
  have h3m : 3 * m = s + 5 - 153 * D ^ 2 := by omega
  have hmz : (3 * m : ℤ) = s + 5 - 153 * (D : ℤ) ^ 2 := by
    have : 153 * D ^ 2 ≤ s + 5 := hlo
    have e : ((s + 5 - 153 * D ^ 2 : ℕ) : ℤ) = s + 5 - 153 * (D : ℤ) ^ 2 := by push_cast [this]; ring
    rw [← e]; exact_mod_cast h3m
  have key : ∀ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m → x ^ 2 ≤ ((3 * D : ℕ) : ℤ) ^ 2 →
      y ^ 2 ≤ ((2 * (3 * D) : ℕ) : ℤ) ^ 2 → z ^ 2 ≤ ((2 * (3 * D) : ℕ) : ℤ) ^ 2 → SumOfAtMost 3 6 (D * s) := by
    intro x y z hxyz bx bY bz
    refine six_of_centres (D * s) (3 * D) 1 2 2 x y z ?_ ?_ ?_ ?_
    · exact natAbs_le_of_sq' x _ (by simpa using bx)
    · exact natAbs_le_of_sq' y _ (by simpa using bY)
    · exact natAbs_le_of_sq' z _ (by simpa using bz)
    · push_cast; linear_combination (-9 * (D : ℤ)) * hxyz + (-3 * (D : ℤ)) * hmz
  rcases hcase with ⟨h4, hne, hb⟩ | ⟨h24, hb⟩
  · obtain ⟨x, y, z, hxyz, bx, bY, bz⟩ := l122a m (3 * D) hne h4 (by
      have : 3 * (3 * D) ^ 2 = 27 * D ^ 2 := by ring
      rw [this]; omega)
    exact key x y z hxyz bx bY bz
  · obtain ⟨x, y, z, hxyz, hx⟩ := rep122_bound m h24
    have hm18 : (m : ℤ) ≤ 18 * (D : ℤ) ^ 2 := by
      have : m ≤ 18 * D ^ 2 := by omega
      exact_mod_cast this
    refine key x y z hxyz ?_ ?_ ?_
    · push_cast; nlinarith
    · push_cast; nlinarith [sq_nonneg x, sq_nonneg z]
    · push_cast; nlinarith [sq_nonneg x, sq_nonneg y]

end Tetrahedral

#print axioms Tetrahedral.six_class122
