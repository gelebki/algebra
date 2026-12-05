import Proofs.Uniform.Residue

/-!
# Window lemmas, generic in the scale

Centre `h = j·H`, form with `S3 = Σ cᵢ³`, `Sc = Σ cᵢ`, `C` with `3C = S3 h³ − Sc h`.
A comb point `w` with `W_lo·H ≤ w ≤ W_hi·H`, and `τ₁ H³ ≤ n ≤ τ₂ H³`.

* `window_upper`: `W_hi³/6 ≤ τ₁ − S3 j³/3` ⟹ `tet w ≤ n − C` (so `m ≥ 0`).
* `window_lower`: `W_lo³/6 ≥ τ₂ − (S3/3 + λ) j³ + ε`, `6 ε H² ≥ 2 Sc j + W_hi` ⟹ `n − C − tet w ≤ λ h³`.
-/

namespace Tetrahedral

theorem window_upper (H j S3 Sc C n w τ₁ Whi : ℚ) (hH : 0 < H) (hj : 0 ≤ j) (hSc : 0 ≤ Sc)
    (hC : 3 * C = S3 * (j * H) ^ 3 - Sc * (j * H)) (hn : τ₁ * H ^ 3 ≤ n)
    (hw0 : 0 ≤ w) (hw : w ≤ Whi * H) (hcond : Whi ^ 3 / 6 ≤ τ₁ - S3 * j ^ 3 / 3) :
    (w ^ 3 - w) / 6 ≤ n - C := by
  have hW0 : 0 ≤ Whi := by
    by_contra h; push_neg at h; nlinarith
  have h1 : w ^ 3 ≤ (Whi * H) ^ 3 := by
    exact pow_le_pow_left₀ hw0 hw 3
  have hH3 : 0 < H ^ 3 := by positivity
  have h2 : (Whi * H) ^ 3 = Whi ^ 3 * H ^ 3 := by ring
  have h3 : Whi ^ 3 * H ^ 3 ≤ (6 * τ₁ - 2 * S3 * j ^ 3) * H ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ hH3.le; linarith
  have hjH : 0 ≤ Sc * (j * H) := by positivity
  nlinarith

theorem window_lower (H j S3 Sc C n w τ₂ Wlo Whi lam ε : ℚ) (hH : 0 < H)
    (hC : 3 * C = S3 * (j * H) ^ 3 - Sc * (j * H)) (hn : n ≤ τ₂ * H ^ 3)
    (hwl : Wlo * H ≤ w) (hwh : w ≤ Whi * H) (hWlo : 0 ≤ Wlo)
    (hcond : Wlo ^ 3 / 6 ≥ τ₂ - (S3 / 3 + lam) * j ^ 3 + ε)
    (hε : 2 * Sc * j + Whi ≤ 6 * ε * H ^ 2) :
    n - C - (w ^ 3 - w) / 6 ≤ lam * (j * H) ^ 3 := by
  have h1 : (Wlo * H) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by positivity) hwl 3
  have hH3 : 0 < H ^ 3 := by positivity
  have h3 : (6 * τ₂ - (2 * S3 + 6 * lam) * j ^ 3 + 6 * ε) * H ^ 3 ≤ Wlo ^ 3 * H ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ hH3.le; linarith
  have h4 : (2 * Sc * j + Whi) * H ≤ 6 * ε * H ^ 3 := by
    have := mul_le_mul_of_nonneg_right hε hH.le
    nlinarith
  nlinarith

end Tetrahedral
