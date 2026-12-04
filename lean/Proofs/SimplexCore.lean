import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Core definitions for sums of simplex numbers (light imports)

`IsEntry k x`: `x = C(j, k)` for some `j ≥ k`. `SumOfAtMost k s n`: `n` is a sum of at most `s`
entries of row `k`. Kept in a file with minimal imports so that large kernel certificates can be
checked without loading all of Mathlib; `Proofs.Simplex` re-exports these definitions.
-/

namespace Simplex

/-- `x` is an entry of row `k`: `x = C(j, k)` for some `j ≥ k`. -/
def IsEntry (k x : ℕ) : Prop := ∃ j, k ≤ j ∧ x = j.choose k

/-- `n` is a sum of at most `s` entries of row `k`. -/
def SumOfAtMost (k s n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ s ∧ (∀ x ∈ l, IsEntry k x) ∧ l.sum = n

end Simplex
