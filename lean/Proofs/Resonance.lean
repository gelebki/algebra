import Proofs.PairForm

/-!
# Resonance in the even–even branch of the dyadic six-term family

`F(x) = Q(2x) = (4x³ − x)/3`, `h = 2ᵏ`, `c = n − 4Q(h)`. Even–even candidates `a = 2x`, `b = 2y` satisfy
`F(x) + F(y) ≡ c (mod h)`, and `M = (c − F(x) − F(y))/h`.

* **`three_mul_F_add`:** `3(F(x) + F(y)) = (x + y)(4(x² − xy + y²) − 1)`, and the second factor is odd.
* **`resonance_forcing`:** if `2ᵏ ∣ F(x) + F(y) − c`, `j ≤ k` and `2ʲ ∣ c`, then `2ʲ ∣ x + y`. So the candidates
  lie on the lines `σ = x + y ≡ 0 (mod 2^{min(k, v₂ c)})`.
* **`even_pair_line`:** `F(x) + F(y) = 2Q(σ) + σd²` with `σ = x + y`, `d = x − y`, so on a line
  `hM = c − 2Q(σ) − σd²` is a quadratic in `d`.
* **`resonant_quotient`:** at resonance (`σ = ℓ·2ᵏ`), `M = K_ℓ − ℓd²` with `K_ℓ = (c − 2Q(ℓh))/h`.
* **`six_of_divisor`:** if `h ∣ n`, `K := n/h + 1 − h² ≡ 3 (mod 8)` and `h² ≤ n/h + 1 ≤ 2h²`, then `n` is a sum of
  at most six tetrahedral numbers. This is the resonant branch with all three pairs centred at `h`; it uses the
  repository's `six_pairs`, which rests on the 8m+3 three-squares theorem.
-/

namespace Weyl

open Simplex

lemma three_mul_F_add (x y : ℤ) :
    3 * (Q (2 * x) + Q (2 * y)) = (x + y) * (4 * (x ^ 2 - x * y + y ^ 2) - 1) := by
  have h1 := six_Q (2 * x); have h2 := six_Q (2 * y)
  have : 6 * (3 * (Q (2 * x) + Q (2 * y))) = 6 * ((x + y) * (4 * (x ^ 2 - x * y + y ^ 2) - 1)) := by
    linear_combination 3 * h1 + 3 * h2
  linarith

/-- **Resonance forcing.** -/
theorem resonance_forcing (k j : ℕ) (hj : j ≤ k) (x y c : ℤ) (hc : (2 : ℤ) ^ j ∣ c)
    (hxy : (2 : ℤ) ^ k ∣ Q (2 * x) + Q (2 * y) - c) : (2 : ℤ) ^ j ∣ x + y := by
  have hjk : (2 : ℤ) ^ j ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hj
  have h1 : (2 : ℤ) ^ j ∣ Q (2 * x) + Q (2 * y) := by
    have := dvd_add (hjk.trans hxy) hc
    simpa using this
  have h3 : (2 : ℤ) ^ j ∣ (x + y) * (4 * (x ^ 2 - x * y + y ^ 2) - 1) := by
    rw [← three_mul_F_add]; exact Dvd.dvd.mul_left h1 3
  have hcop : IsCoprime ((2 : ℤ) ^ j) (4 * (x ^ 2 - x * y + y ^ 2) - 1) := by
    apply IsCoprime.pow_left
    exact ⟨2 * (x ^ 2 - x * y + y ^ 2), -1, by ring⟩
  exact hcop.dvd_of_dvd_mul_right h3

/-- **The line formula.** -/
lemma even_pair_line (x y : ℤ) : Q (2 * x) + Q (2 * y) = 2 * Q (x + y) + (x + y) * (x - y) ^ 2 := by
  have := pair_even (x + y) (x - y)
  rw [show x + y + (x - y) = 2 * x by ring, show x + y - (x - y) = 2 * y by ring] at this
  exact this

/-- **The quotient on a resonant line** `x + y = ℓh`. -/
theorem resonant_quotient (h ℓ x y c : ℤ) (hl : x + y = ℓ * h) :
    c - Q (2 * x) - Q (2 * y) = (c - 2 * Q (ℓ * h)) - h * (ℓ * (x - y) ^ 2) := by
  rw [show c - Q (2 * x) - Q (2 * y) = c - (Q (2 * x) + Q (2 * y)) by ring, even_pair_line, hl]; ring

/-- **Six terms from a divisor in the resonant window.** -/
theorem six_of_divisor (n h : ℕ) (hdiv : h ∣ n) (hlo : h ^ 2 ≤ n / h + 1) (hhi : n / h + 1 - h ^ 2 ≤ h ^ 2)
    (hK : (n / h + 1 - h ^ 2) % 8 = 3) : SumOfAtMost 3 6 n := by
  obtain ⟨q, rfl⟩ := hdiv
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0; simp at hK
  have hq : h * q / h = q := Nat.mul_div_cancel_left q hpos
  rw [hq] at hlo hhi hK
  have key := Tetrahedral.six_pairs h (q + 1 - h ^ 2) hK hhi
  have : h ^ 3 - h + h * (q + 1 - h ^ 2) = h * q := by
    have h3 : h ≤ h ^ 3 := by
      calc h = h ^ 1 := (pow_one h).symm
        _ ≤ h ^ 3 := Nat.pow_le_pow_right hpos (by norm_num)
    zify [h3, hlo]
    ring
  rwa [this] at key

end Weyl
