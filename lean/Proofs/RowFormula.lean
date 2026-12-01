import Mathlib

/-!
# The k-th row formula

The table:
  k=1: 1 2 3 4 5 …
  k=2: 1 3 6 10 15 …
  k=3: 1 4 10 20 35 …
  k=4: 1 5 15 35 70 …
Each row is the running sums of the row above. Claim:

  a_n(k) = n(n+1)…(n+k-1) / k!   for k ≥ 1.

We prove the division-free form  a_n(k) · k! = n(n+1)…(n+k-1)  by induction on k,
with an inner induction on n in the step, then divide by k!.
-/

namespace RowFormula

open Finset

/-- `a k n` = the n-th entry of row k.
Row 1 is `n`; row k+1 at n is the sum of the first n entries of row k.
(Row 0 is not part of the table; its value is never used.) -/
def a : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => n
  | k + 2, n => ∑ i ∈ Icc 1 n, a (k + 1) i

-- Sanity check against the handwritten table (rows 1–4, n = 1..10).
#eval (List.range 4).map fun k => (List.range 10).map fun n => a (k + 1) (n + 1)

/-- Main theorem, division-free: `a_n(j+1) · (j+1)! = n(n+1)…(n+j)`. -/
theorem a_mul_factorial (j : ℕ) :
    ∀ n, a (j + 1) n * (j + 1).factorial = ∏ m ∈ range (j + 1), (n + m) := by
  induction j with
  | zero =>
    -- Base case k = 1: a_n(1) · 1! = n.
    intro n
    simp [a]
  | succ j ihk =>
    -- Step k = j+1 → k+1 = j+2, proved by induction on n.
    intro n
    induction n with
    | zero =>
      -- n = 0: empty sum on the left, factor (0 + 0) = 0 on the right.
      show (∑ i ∈ Icc 1 0, a (j + 1) i) * (j + 2).factorial = ∏ m ∈ range (j + 2), (0 + m)
      rw [prod_range_succ']
      simp
    | succ n ihn =>
      -- One more term in the running sum: a_{n+1}(k+1) = a_n(k+1) + a_{n+1}(k).
      have hs : a (j + 2) (n + 1) = a (j + 2) n + a (j + 1) (n + 1) := by
        show (∑ i ∈ Icc 1 (n + 1), a (j + 1) i) = (∑ i ∈ Icc 1 n, a (j + 1) i) + a (j + 1) (n + 1)
        exact sum_Icc_succ_top (by omega) _
      -- n(n+1)…(n+j+1) = [(n+1)…(n+j+1)] · n
      have e1 : ∏ m ∈ range (j + 2), (n + m) = (∏ m ∈ range (j + 1), (n + 1 + m)) * n := by
        rw [prod_range_succ', add_zero]
        congr 1
        exact prod_congr rfl fun i _ => by ring
      -- (n+1)(n+2)…(n+j+2) = [(n+1)…(n+j+1)] · (n+j+2)
      have e2 : ∏ m ∈ range (j + 2), (n + 1 + m)
          = (∏ m ∈ range (j + 1), (n + 1 + m)) * (n + 1 + (j + 1)) :=
        prod_range_succ _ _
      calc a (j + 2) (n + 1) * (j + 2).factorial
          = a (j + 2) n * (j + 2).factorial
              + (j + 2) * (a (j + 1) (n + 1) * (j + 1).factorial) := by
            rw [hs, Nat.factorial_succ (j + 1)]; ring
        _ = ∏ m ∈ range (j + 2), (n + m)
              + (j + 2) * ∏ m ∈ range (j + 1), (n + 1 + m) := by
            rw [ihn, ihk (n + 1)]
        _ = ∏ m ∈ range (j + 2), (n + 1 + m) := by
            rw [e1, e2]; ring

/-- The formula as written on the sheet: `a_n(k) = (∏_{m=0}^{k-1} (n+m)) / k!` for `k ≥ 1`. -/
theorem a_eq (k n : ℕ) (hk : 1 ≤ k) :
    a k n = (∏ m ∈ range k, (n + m)) / k.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← a_mul_factorial j n, Nat.mul_div_cancel _ (Nat.factorial_pos _)]

end RowFormula

#print axioms RowFormula.a_eq
