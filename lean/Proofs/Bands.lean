import Proofs.Hua

/-!
# Seven offsets around a common centre: the exact band identity and its transport

`Q(x) = (x³ − x)/6` (`Weyl.Q`). For seven offsets `z₀, …, z₆` with `Σ zᵢ = 0`:

* **`band_identity`:** `6·Σ Q(h + zᵢ) = 42·Q(h) + 3h·Σ zᵢ² + Σ zᵢ³`.
  With `S = Σ zᵢ²/2` and `T = Σ zᵢ³/6`, this reads `Σ Q(h + zᵢ) = 7Q(h) + hS + T`.
* **`S_int`, `T_int`:** `2 ∣ Σ zᵢ²` and `6 ∣ Σ zᵢ³` whenever `Σ zᵢ = 0`.
* **`band_transport`:** moving the centre from `h` to `h + 1` changes the sum by `7(Q(h+1) − Q(h)) + S`.
  Since consecutive bands `[7Q(H+1), 7Q(H+2))` have length `7(Q(H+2) − Q(H+1))`, a witness's position in its
  band moves by `S − 7(H+1)` (`band_drift`). Witnesses with different `S` drift by different amounts.
-/

namespace Weyl

open Finset

lemma six_Q_shift (h z : ℤ) : 6 * Q (h + z) = 6 * Q h + (3 * h ^ 2 - 1) * z + 3 * h * z ^ 2 + z ^ 3 := by
  rw [six_Q, six_Q]; ring

/-- **The band identity** (`Σ z = 0`). -/
theorem band_identity (h : ℤ) (z : Fin 7 → ℤ) (hj : ∑ i, z i = 0) :
    6 * ∑ i, Q (h + z i) = 42 * Q h + 3 * h * ∑ i, z i ^ 2 + ∑ i, z i ^ 3 := by
  rw [mul_sum]
  simp_rw [six_Q_shift]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hj]
  push_cast; ring

lemma S_int (z : Fin 7 → ℤ) (hj : ∑ i, z i = 0) : 2 ∣ ∑ i, z i ^ 2 := by
  have : ∑ i, z i ^ 2 = ∑ i, (z i ^ 2 - z i) := by rw [sum_sub_distrib, hj, sub_zero]
  rw [this]; apply dvd_sum; intro i _
  exact ⟨(z i) * (z i - 1) / 2, by
    have := Int.emod_two_eq_zero_or_one (z i)
    rcases this with h | h
    · obtain ⟨k, hk⟩ : 2 ∣ z i := Int.dvd_of_emod_eq_zero h
      rw [hk]; rw [show 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) by
        rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring]; exact Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    · obtain ⟨k, hk⟩ : 2 ∣ z i - 1 := Int.dvd_of_emod_eq_zero (by omega)
      have hz : z i = 2 * k + 1 := by omega
      rw [hz]; rw [show (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k by
        rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)]
      ring⟩

lemma T_int (z : Fin 7 → ℤ) (hj : ∑ i, z i = 0) : 6 ∣ ∑ i, z i ^ 3 := by
  have : ∑ i, z i ^ 3 = ∑ i, (z i ^ 3 - z i) := by rw [sum_sub_distrib, hj, sub_zero]
  rw [this]; exact dvd_sum fun i _ => six_dvd (z i)

/-- **Transport.** `6·Σ Q(h + 1 + zᵢ) = 6·Σ Q(h + zᵢ) + 42(Q(h+1) − Q(h)) + 3 Σ zᵢ²`. -/
theorem band_transport (h : ℤ) (z : Fin 7 → ℤ) (hj : ∑ i, z i = 0) :
    6 * ∑ i, Q (h + 1 + z i) = 6 * ∑ i, Q (h + z i) + 42 * (Q (h + 1) - Q h) + 3 * ∑ i, z i ^ 2 := by
  have h1 := band_identity (h + 1) z hj
  have h0 := band_identity h z hj
  rw [h1, h0]; ring

/-- **Drift.** For centre `H` and the band `[7Q(H+1), 7Q(H+2))`, write `p = Σ Q(H + zᵢ) − 7Q(H+1)` and
`p' = Σ Q(H + 1 + zᵢ) − 7Q(H+2)`. Then `6(p' − p) = 3 Σ zᵢ² − 42(H + 1)`, i.e. `p' = p + S − 7(H+1)`. -/
theorem band_drift (H : ℤ) (z : Fin 7 → ℤ) (hj : ∑ i, z i = 0) :
    6 * ((∑ i, Q (H + 1 + z i) - 7 * Q (H + 2)) - (∑ i, Q (H + z i) - 7 * Q (H + 1))) =
      3 * ∑ i, z i ^ 2 - 42 * (H + 1) := by
  have ht := band_transport H z hj
  have q2 := six_Q (H + 2); have q1 := six_Q (H + 1); have q0 := six_Q H
  have : 6 * ∑ i, Q (H + 1 + z i) - 6 * ∑ i, Q (H + z i) = 42 * (Q (H + 1) - Q H) + 3 * ∑ i, z i ^ 2 := by
    linarith
  linear_combination this - 7 * q2 + 14 * q1 - 7 * q0
end Weyl
