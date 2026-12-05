import Mathlib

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
