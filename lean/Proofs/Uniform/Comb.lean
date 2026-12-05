import Proofs.Uniform.ThreeRoots

/-!
# Comb points in terms of the state digits

With `H = 2^a`, `λ = ω % H`, `Ω = ω / H`, `I = Ω % 32`, `Z = Ω / 32` and `t ≤ 5`:

* `ω % (H·2^t) = λ + H·(I % 2^t)`;
* `ω / (H·2^t) = I / 2^t + 2^(5−t)·Z`.

So the comb point `w = ω % (H 2^t) + k H 2^t` has position `W = w/H = λ/H + (I % 2^t) + k 2^t` and
`w − ω = H 2^t (k − I/2^t − 2^(5−t) Z)`.
-/

namespace Tetrahedral

lemma omega_split (ω H : ℕ) (hH : 0 < H) :
    ω = ω % H + H * ((ω / H) % 32) + H * 32 * ((ω / H) / 32) := by
  have h1 := Nat.mod_add_div ω H
  have h2 := Nat.mod_add_div (ω / H) 32
  calc ω = ω % H + H * (ω / H) := h1.symm
    _ = ω % H + H * ((ω / H) % 32 + 32 * ((ω / H) / 32)) := by rw [h2]
    _ = _ := by ring

theorem comb_mod (ω a t : ℕ) (ht : t ≤ 5) :
    ω % (2 ^ a * 2 ^ t) = ω % 2 ^ a + 2 ^ a * ((ω / 2 ^ a) % 32 % 2 ^ t) := by
  rw [Nat.mod_mul]
  congr 2
  have h32 : 2 ^ t ∣ 32 := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact pow_dvd_pow 2 ht
  rw [Nat.mod_mod_of_dvd _ h32]

theorem comb_div (ω a t : ℕ) (ht : t ≤ 5) :
    ω / (2 ^ a * 2 ^ t) = (ω / 2 ^ a) % 32 / 2 ^ t + 2 ^ (5 - t) * ((ω / 2 ^ a) / 32) := by
  rw [← Nat.div_div_eq_div_mul]
  set Ω := ω / 2 ^ a
  have h2 := Nat.mod_add_div Ω 32
  have h32 : (32 : ℕ) = 2 ^ t * 2 ^ (5 - t) := by
    rw [← pow_add, show t + (5 - t) = 5 by omega]; norm_num
  have hpos : 0 < 2 ^ t := by positivity
  conv_lhs => rw [← h2]
  rw [h32, mul_assoc, Nat.add_mul_div_left _ _ hpos]

end Tetrahedral

namespace Tetrahedral

/-- Comb point of the even root: `w = ω % 2^(b+1) + k 2^(b+1)` gives `2^b ∣ tet w − n`. -/
theorem comb_dvd_even (ω n b k K : ℕ) (hK : b ≤ K) (hroot : (2 : ℤ) ^ K ∣ (tet ω : ℤ) - n) :
    (2 : ℤ) ^ b ∣ (tet (ω % 2 ^ (b + 1) + k * 2 ^ (b + 1)) : ℤ) - n := by
  have hw : (2 : ℤ) ^ (b + 1) ∣ ((ω % 2 ^ (b + 1) + k * 2 ^ (b + 1) : ℕ) : ℤ) - ω := by
    have := natmod_sub ω (2 ^ (b + 1))
    push_cast at this ⊢
    refine ⟨k - (ω / 2 ^ (b + 1) : ℕ), ?_⟩
    push_cast; linarith
  have h1 := tet_congr_even _ ω b hw
  have h2 : (2 : ℤ) ^ b ∣ (tet ω : ℤ) - n := dvd_trans (pow_dvd_pow 2 hK) hroot
  have := dvd_add h1 h2; simpa using this

/-- Comb point of an odd root: `w = ω % 2^b + k 2^b` gives `2^b ∣ tet w − n` (`b ≥ 1`). -/
theorem comb_dvd_odd (ω n b k K : ℕ) (hb : 1 ≤ b) (hK : b ≤ K) (hω : ω % 2 = 1)
    (hroot : (2 : ℤ) ^ K ∣ (tet ω : ℤ) - n) :
    (2 : ℤ) ^ b ∣ (tet (ω % 2 ^ b + k * 2 ^ b) : ℤ) - n := by
  have h2b : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
  have hwodd : (ω % 2 ^ b + k * 2 ^ b) % 2 = 1 := by
    have : (k * 2 ^ b) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2b k)
    rw [Nat.add_mod, Nat.mod_mod_of_dvd ω h2b, this, hω]
  have hw : (2 : ℤ) ^ b ∣ ((ω % 2 ^ b + k * 2 ^ b : ℕ) : ℤ) - ω := by
    have := natmod_sub ω (2 ^ b)
    push_cast at this ⊢
    refine ⟨k - (ω / 2 ^ b : ℕ), ?_⟩
    push_cast; linarith
  have h1 := tet_congr_odd _ ω b hwodd hω hw
  have h2 : (2 : ℤ) ^ b ∣ (tet ω : ℤ) - n := dvd_trans (pow_dvd_pow 2 hK) hroot
  have := dvd_add h1 h2; simpa using this

/-- `2^b ∣ C` when `3C = S3 h³ − Sc h` and `2^b ∣ h`. -/
theorem C_dvd (C S3 Sc h b : ℤ) (hb : 0 ≤ b) (hC : 3 * C = S3 * h ^ 3 - Sc * h)
    (hh : (2 : ℤ) ^ b.toNat ∣ h) : (2 : ℤ) ^ b.toNat ∣ C := by
  apply pow_dvd_of_three_mul
  rw [hC]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hh (by norm_num)) _) (dvd_mul_of_dvd_right hh _)

end Tetrahedral

namespace Tetrahedral

/-- Position bounds of a comb point from the box bounds on `λ = ω mod H`. -/
theorem comb_pos_bounds (ω a t k E plo phi : ℕ) (ht : t ≤ 5)
    (hlo : (plo : ℚ) / 2 ^ E * 2 ^ a ≤ (ω % 2 ^ a : ℕ))
    (hhi : ((ω % 2 ^ a : ℕ) : ℚ) ≤ (phi : ℚ) / 2 ^ E * 2 ^ a) :
    let B := (ω / 2 ^ a) % 32 % 2 ^ t + k * 2 ^ t
    let w := ω % (2 ^ a * 2 ^ t) + k * (2 ^ a * 2 ^ t)
    ((plo + B * 2 ^ E : ℕ) : ℚ) / 2 ^ E * 2 ^ a ≤ (w : ℚ) ∧
      (w : ℚ) ≤ ((phi + B * 2 ^ E : ℕ) : ℚ) / 2 ^ E * 2 ^ a := by
  intro B w
  have hw : w = ω % 2 ^ a + 2 ^ a * B := by
    show ω % (2 ^ a * 2 ^ t) + k * (2 ^ a * 2 ^ t) = _
    rw [comb_mod ω a t ht]; ring
  have hE : (0 : ℚ) < 2 ^ E := by positivity
  rw [hw]
  push_cast
  constructor
  · have : ((plo : ℚ) + B * 2 ^ E) / 2 ^ E * 2 ^ a = (plo : ℚ) / 2 ^ E * 2 ^ a + 2 ^ a * B := by
      field_simp
    rw [this]; linarith
  · have : ((phi : ℚ) + B * 2 ^ E) / 2 ^ E * 2 ^ a = (phi : ℚ) / 2 ^ E * 2 ^ a + 2 ^ a * B := by
      field_simp
    rw [this]; linarith

end Tetrahedral
