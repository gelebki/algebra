import Proofs.Uniform.Roots
import Proofs.Unconditional

/-!
# Residues of the certificate quotient `m`, generic in the scale

For a centre `h = 2^b`, a form with `Sc = Σ cᵢ`, `S3 = Σ cᵢ³`, `C = Σ 2·tet(cᵢ h)`
(so `3C = S3·h³ − Sc·h`), an approximate root `ω` with `2^(b+t) ∣ tet ω − n`, and a comb point
`w = ω + 2^b U`, the quotient `m = (n − C − tet w)/2^b` satisfies

  `2^t ∣ 6m − (2·Sc − U·(3ω² − 1))`     (`t ≤ b`).

So `m mod 2^(t-1)` is a function of `ω mod 2^t` and `U mod 2^t` only — independent of `a`.
-/

namespace Tetrahedral

theorem m_residue (b t : ℕ) (htb : t ≤ b) (n C m U : ℤ) (ω w : ℕ) (Sc S3 : ℤ)
    (hroot : (2 : ℤ) ^ (b + t) ∣ (tet ω : ℤ) - n)
    (hw : (w : ℤ) = ω + 2 ^ b * U)
    (hC : 3 * C = S3 * (2 ^ b) ^ 3 - Sc * 2 ^ b)
    (hm : 2 ^ b * m = n - C - tet w) :
    (2 : ℤ) ^ t ∣ 6 * m - (2 * Sc - U * (3 * (ω : ℤ) ^ 2 - 1)) := by
  obtain ⟨r, hr⟩ := hroot
  have h6w := six_mul_tet_int w
  have h6o := six_mul_tet_int ω
  obtain ⟨d, rfl⟩ : ∃ d, b = t + d := ⟨b - t, by omega⟩
  refine ⟨-6 * r * 2 ^ t * 0 - 6 * r - 2 * S3 * (2 ^ t * 2 ^ d) * 2 ^ d - 3 * ω * 2 ^ d * U ^ 2
      - (2 ^ t * 2 ^ d) * 2 ^ d * U ^ 3, ?_⟩
  have hP : (2 : ℤ) ^ (t + d) = 2 ^ t * 2 ^ d := pow_add 2 t d
  have hP2 : (2 : ℤ) ^ (t + d + t) = 2 ^ t * 2 ^ d * 2 ^ t := by rw [pow_add, pow_add]
  rw [hP] at hw hC hm
  rw [hP2] at hr
  have hT : (2 : ℤ) ^ t ≠ 0 := by positivity
  have hD : (2 : ℤ) ^ d ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero hT hD)
  rw [hw] at h6w
  linear_combination 6 * hm - h6w - 2 * hC + h6o - 6 * hr

end Tetrahedral
