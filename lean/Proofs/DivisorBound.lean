import Mathlib

/-!
# The divisor bound `τ(n) ≪ n^{1/m}`

**Theorem.** For every `m ≥ 1` and `n ≥ 1`:  `τ(n)^m ≤ (m!·2^m)^{2^m} · n`.

So the number of divisors grows more slowly than any power `n^δ`. Proof: `τ(n) = ∏ (kₚ + 1)` over
the prime powers `p^{kₚ} ∥ n`. Each factor satisfies `(k+1)^m ≤ m!·2^m·p^k`, and even
`(k+1)^m ≤ p^k` when `p ≥ 2^m`; only the fewer than `2^m` primes below `2^m` cost a constant.
-/

namespace Divisor

open Finset

/-- `(k+1)^m ≤ m!·2^m·2^k`. -/
lemma pow_le_two_pow (m k : ℕ) : (k + 1) ^ m ≤ m.factorial * 2 ^ m * 2 ^ k := by
  have h1 : (k + 1) ^ m ≤ (k + m).descFactorial m := by
    have := Nat.pow_sub_le_descFactorial (k + m) m
    rwa [show k + m + 1 - m = k + 1 by omega] at this
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 := Nat.choose_le_two_pow (k + m) m
  calc (k + 1) ^ m ≤ m.factorial * (k + m).choose m := h1
    _ ≤ m.factorial * 2 ^ (k + m) := Nat.mul_le_mul_left _ h2
    _ = m.factorial * 2 ^ m * 2 ^ k := by rw [pow_add]; ring

/-- For `p ≥ 2^m`: `(k+1)^m ≤ p^k`. -/
lemma pow_le_large (m k p : ℕ) (hp : 2 ^ m ≤ p) : (k + 1) ^ m ≤ p ^ k := by
  have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  calc (k + 1) ^ m ≤ (2 ^ k) ^ m := Nat.pow_le_pow_left h1 m
    _ = (2 ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ p ^ k := Nat.pow_le_pow_left hp k

/-- The local constant: `m!·2^m` for small primes, `1` for `p ≥ 2^m`. -/
def c (m p : ℕ) : ℕ := if p < 2 ^ m then m.factorial * 2 ^ m else 1

lemma local_le (m k p : ℕ) (hp : 2 ≤ p) : (k + 1) ^ m ≤ c m p * p ^ k := by
  unfold c
  split_ifs with h
  · refine le_trans (pow_le_two_pow m k) ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp k)
  · rw [one_mul]; exact pow_le_large m k p (by omega)

/-- **Divisor bound.** `τ(n)^m ≤ (m!·2^m)^{2^m}·n` for `n ≥ 1`. -/
theorem divisor_bound (m n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ m ≤ (m.factorial * 2 ^ m) ^ (2 ^ m) * n := by
  rw [Nat.card_divisors hn, ← prod_pow]
  have hloc : ∀ p ∈ n.primeFactors, (n.factorization p + 1) ^ m ≤
      c m p * p ^ (n.factorization p) :=
    fun p hp => local_le m _ p (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod := prod_le_prod' hloc
  rw [prod_mul_distrib] at hprod
  have hn' : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  rw [hn'] at hprod
  have hc : ∏ p ∈ n.primeFactors, c m p ≤ (m.factorial * 2 ^ m) ^ (2 ^ m) := by
    have h1 : ∏ p ∈ n.primeFactors, c m p =
        ∏ p ∈ n.primeFactors.filter (· < 2 ^ m), (m.factorial * 2 ^ m) := by
      rw [prod_filter]
      exact prod_congr rfl fun p _ => by unfold c; split_ifs <;> rfl
    rw [h1, prod_const]
    have h2 : (n.primeFactors.filter (· < 2 ^ m)).card ≤ 2 ^ m := by
      calc (n.primeFactors.filter (· < 2 ^ m)).card ≤ (range (2 ^ m)).card :=
            card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
        _ = 2 ^ m := card_range _
    exact Nat.pow_le_pow_right (by positivity) h2
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ m
      ≤ (∏ p ∈ n.primeFactors, c m p) * n := hprod
    _ ≤ (m.factorial * 2 ^ m) ^ (2 ^ m) * n := Nat.mul_le_mul_right _ hc

end Divisor

#print axioms Divisor.divisor_bound
