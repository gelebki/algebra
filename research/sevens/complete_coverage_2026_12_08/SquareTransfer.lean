import Mathlib

namespace Tetrahedral.SquareTransfer

/-- If the source diagonal form represents T, multiplying its coordinates
    by fixed natural factors gives a target representation of M whenever
    the three coefficient identities and the corresponding norm identity hold. -/
theorem transfer (a b c u v w s t j D N M T : ℕ)
    (hD : 0 < D)
    (ha : D * a * s ^ 2 = N * u)
    (hb : D * b * t ^ 2 = N * v)
    (hc : D * c * j ^ 2 = N * w)
    (hM : D * M = N * T)
    (hT : ∃ x y z : ℕ, u * x ^ 2 + v * y ^ 2 + w * z ^ 2 = T) :
    ∃ x y z : ℕ, a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = M := by
  obtain ⟨x, y, z, he⟩ := hT
  refine ⟨s * x, t * y, j * z, Nat.eq_of_mul_eq_mul_left hD ?_⟩
  calc
    D * (a * (s*x)^2 + b * (t*y)^2 + c * (j*z)^2) =
        (D*a*s^2)*x^2 + (D*b*t^2)*y^2 + (D*c*j^2)*z^2 := by ring
    _ = N * (u*x^2 + v*y^2 + w*z^2) := by rw [ha,hb,hc]; ring
    _ = D * M := by rw [he, hM]

theorem two_three_four (m : ℕ)
    (h : ∃ x y z : ℕ, x ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 = m) :
    ∃ x y z : ℕ, 2 * x ^ 2 + 3 * y ^ 2 + 4 * z ^ 2 = 2 * m := by
  obtain ⟨x, y, z, he⟩ := h
  refine transfer 2 3 4 1 6 2 1 2 1 1 2 (2*m) m (by decide)
    (by decide) (by decide) (by decide) (by simp) ⟨x,z,y,?_⟩
  nlinarith

#print axioms transfer
#print axioms two_three_four

end Tetrahedral.SquareTransfer
