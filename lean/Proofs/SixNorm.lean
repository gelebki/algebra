import Proofs.SixDyadic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# A bounded norm criterion for the dyadic six-term family

* **`mod4_of_prime_factors`:** an odd `m ≥ 1` with no prime factor `≡ 3 (mod 4)` is `≡ 1 (mod 4)`.
* **`sos_of_norm_cond`:** if `M ≡ 1 (mod 4)` and no prime `p ≡ 3 (mod 4)` with `p² ≤ M` divides `M`, then
  `M = x² + y²`. (A prime `q ≡ 3 (mod 4)` dividing `M` would satisfy `q² > M`; then `M = q·m` with `m < q`, every
  prime factor of `m` is `≡ 1 (mod 4)`, and `M ≡ 3 (mod 4)`.) This uses Mathlib's `Nat.eq_sq_add_sq_iff`.
* **`six_of_norm`:** with `n = 4Q(h) + hM + Q(a) + Q(b)`, `M ≤ h²` and the criterion above, `n` is a sum of at
  most six tetrahedral numbers. The bound `M ≤ h²` makes the box `s, t ≤ h` automatic.

This is a sufficient condition only: it ignores even powers of primes `≡ 3 (mod 4)`, and quotients in
`(h², 2h²]` that have a representation inside the box.
-/

namespace Weyl

open Simplex

lemma mod4_of_prime_factors : ∀ m : ℕ, 0 < m → m % 2 = 1 → (∀ p : ℕ, p.Prime → p ∣ m → p % 4 ≠ 3) → m % 4 = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; omega
  | one => intros; rfl
  | prime p hp =>
    intro _ hodd h
    have := h p hp dvd_rfl
    omega
  | mul a b iha ihb =>
    intro hpos hodd h
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have hodd' : Odd (a * b) := Nat.odd_iff.mpr hodd
    have hao : a % 2 = 1 := Nat.odd_iff.mp (Nat.Odd.of_mul_left hodd')
    have hbo : b % 2 = 1 := Nat.odd_iff.mp (Nat.Odd.of_mul_right hodd')
    have ha := iha ha0 hao (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
    have hb := ihb hb0 hbo (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    rw [Nat.mul_mod, ha, hb]

/-- **The norm criterion.** -/
theorem sos_of_norm_cond (M : ℕ) (hM4 : M % 4 = 1)
    (hsmall : ∀ p : ℕ, p.Prime → p % 4 = 3 → p * p ≤ M → ¬ p ∣ M) : ∃ x y, M = x ^ 2 + y ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hq3
  exfalso
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ M := Nat.dvd_of_mem_primeFactors hq
  have hbig : M < q * q := by
    by_contra hle; push Not at hle; exact hsmall q hqp hq3 hle hqd
  obtain ⟨m, rfl⟩ := hqd
  have hq0 : 0 < q := hqp.pos
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hM4)
  have hmq : m < q := by
    by_contra hc; push Not at hc
    exact absurd (Nat.mul_le_mul_left q hc) (by omega)
  have hmodd : m % 2 = 1 := by
    have : Odd (q * m) := Nat.odd_iff.mpr (by omega)
    exact Nat.odd_iff.mp (Nat.Odd.of_mul_right this)
  have hm4 := mod4_of_prime_factors m hm0 hmodd (fun p hp hd hp3 => by
    have hpm : p ≤ m := Nat.le_of_dvd hm0 hd
    exact hsmall p hp hp3 (le_trans (Nat.mul_le_mul (le_trans hpm hmq.le) hpm) le_rfl)
      (dvd_mul_of_dvd_right hd q))
  have : q * m % 4 = 3 := by rw [Nat.mul_mod, hq3, hm4]
  omega

/-- **Six terms from the bounded norm criterion.** -/
theorem six_of_norm (n h a b M : ℕ) (hn : (n : ℤ) = 4 * Q h + h * M + Q a + Q b) (hMh : M ≤ h ^ 2)
    (hM4 : M % 4 = 1) (hsmall : ∀ p : ℕ, p.Prime → p % 4 = 3 → p * p ≤ M → ¬ p ∣ M) :
    SumOfAtMost 3 6 n := by
  obtain ⟨x, y, hxy⟩ := sos_of_norm_cond M hM4 hsmall
  have hx : x ≤ h := by
    have : x ^ 2 ≤ h ^ 2 := le_trans (by rw [hxy]; omega) hMh
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  have hy : y ≤ h := by
    have : y ^ 2 ≤ h ^ 2 := le_trans (by rw [hxy]; omega) hMh
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  refine six_of_dyadic n h a b x y (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hx)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hy) ?_
  rw [hn, hxy]; push_cast; ring

end Weyl
