import Mathlib

/-!
# Euclid: there are infinitely many primes

Proved from basic facts only (factorial, divisibility, smallest prime factor),
without using Mathlib's own `Nat.exists_infinite_primes`.

Idea: for any `n`, look at `N = n! + 1`. Its smallest prime factor `p` cannot be
`≤ n`, because then `p` would divide both `n!` and `n! + 1`, hence divide `1`.
-/

/-- For every `n` there is a prime `p ≥ n`. -/
theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
  -- Step 1: N = n! + 1 is not 1 (because n! ≥ 1), so it has a prime factor.
  have hN : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime hN
  -- Step 2: take p = the smallest prime factor of N.
  refine ⟨(n.factorial + 1).minFac, ?_, hp⟩
  -- Step 3: suppose instead p < n.
  by_contra h
  push Not at h
  -- then p divides n! (it is one of the factors 1·2·…·n) …
  have h1 : (n.factorial + 1).minFac ∣ n.factorial := Nat.dvd_factorial hp.pos h.le
  -- … and p divides N = n! + 1 by choice of p …
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  -- … so p divides the difference, 1.
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  -- But a prime is > 1, so it cannot divide 1. Contradiction.
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- The set of primes is infinite. -/
theorem primes_infinite : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => by
    obtain ⟨p, hle, hp⟩ := exists_prime_ge (a + 1)
    exact ⟨p, hp, by omega⟩

-- Check that nothing was faked: should list only propext, Classical.choice, Quot.sound.
#print axioms primes_infinite
