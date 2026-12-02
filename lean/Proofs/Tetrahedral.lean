import Proofs.Simplex
import Proofs.ThreeSquares.Main

/-!
# From triangular to tetrahedral: the pairing bridge

Write the tetrahedral numbers as `tet y = C(y+1, 3) = (y³ − y)/6` (so `tet 0 = tet 1 = 0`,
`tet 2 = 1`, `tet 3 = 4`, `tet 4 = 10`, …).

**Pairing identity.** For `t ≤ x`:

  tet (x + t) + tet (x − t) = 2 · tet x + x · t²

Three such pairs give six tetrahedral numbers adding up to `x³ − x + x · (t₁² + t₂² + t₃²)`,
and the bracket is a sum of three squares. Combined with the three-square theorem we proved
for numbers `≡ 3 (mod 8)`:

  if `S ≡ 3 (mod 8)` and `S ≤ x²`, then `x³ − x + x·S` is a sum of at most 6 tetrahedral numbers.

This turns the row-2 machinery into a row-3 statement.
-/

namespace Tetrahedral

open Simplex

/-- The tetrahedral number `C(y+1, 3) = (y³ − y)/6`. -/
def tet (y : ℕ) : ℕ := (y + 1).choose 3

lemma six_mul_tet (y : ℕ) : 6 * tet y = (y + 1) * y * (y - 1) := by
  unfold tet
  rw [Nat.choose_eq_descFactorial_div_factorial, show (3 : ℕ).factorial = 6 by rfl]
  have hdvd : 6 ∣ (y + 1).descFactorial 3 := by
    have := Nat.factorial_dvd_descFactorial (y + 1) 3
    rwa [show (3 : ℕ).factorial = 6 by rfl] at this
  rw [Nat.mul_div_cancel' hdvd, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero,
    show y + 1 - 2 = y - 1 by omega, show y + 1 - 1 = y by omega, show y + 1 - 0 = y + 1 by omega]
  ring

/-- `6 · tet y = y³ − y` (over the integers). -/
lemma six_mul_tet_int (y : ℕ) : 6 * (tet y : ℤ) = (y : ℤ) ^ 3 - y := by
  have h := six_mul_tet y
  rcases y with _ | y
  · norm_num [tet, Nat.choose_eq_zero_of_lt]
  · have h2 : 6 * tet (y + 1) = (y + 2) * (y + 1) * y := by
      rw [h, Nat.add_sub_cancel]
    have h' : (6 * tet (y + 1) : ℤ) = ((y + 2) * (y + 1) * y : ℕ) := by exact_mod_cast h2
    rw [h']
    push_cast
    ring

/-- **Pairing identity**: `tet (x + t) + tet (x − t) = 2 · tet x + x · t²` for `t ≤ x`. -/
theorem pair_identity (x t : ℕ) (ht : t ≤ x) :
    tet (x + t) + tet (x - t) = 2 * tet x + x * t ^ 2 := by
  have h1 := six_mul_tet_int (x + t)
  have h2 := six_mul_tet_int (x - t)
  have h3 := six_mul_tet_int x
  have key : (6 : ℤ) * (tet (x + t) + tet (x - t)) = 6 * (2 * tet x + x * t ^ 2) := by
    push_cast [Nat.cast_sub ht] at h1 h2 h3 ⊢
    linear_combination h1 + h2 - 2 * h3
  have := mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) key
  exact_mod_cast this

/-- Nonzero tetrahedral numbers are entries of row 3. -/
lemma isEntry_tet {y : ℕ} (hy : tet y ≠ 0) : IsEntry 3 (tet y) := by
  refine ⟨y + 1, ?_, rfl⟩
  by_contra h
  exact hy (Nat.choose_eq_zero_of_lt (by omega))

lemma sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha] <;> simpa using ih

/-- A list of tetrahedral numbers, with the zeros dropped, witnesses `SumOfAtMost 3`. -/
lemma sumOfAtMost_of_tets (ys : List ℕ) (n : ℕ) (hsum : (ys.map tet).sum = n) :
    SumOfAtMost 3 ys.length n := by
  refine ⟨(ys.map tet).filter (· ≠ 0), ?_, ?_, by rw [sum_filter_ne_zero, hsum]⟩
  · exact (List.length_filter_le _ _).trans (by simp)
  · intro v hv
    rw [List.mem_filter] at hv
    obtain ⟨hv, hne⟩ := hv
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
    exact isEntry_tet (by simpa using hne)

/-- **Six-pair theorem.** If `S ≡ 3 (mod 8)` and `S ≤ x²`, then `x³ − x + x·S` is a sum of at
most six tetrahedral numbers. Uses the three-square theorem proved in `ThreeSquares`. -/
theorem six_pairs (x S : ℕ) (hS : S % 8 = 3) (hSx : S ≤ x ^ 2) :
    SumOfAtMost 3 6 (x ^ 3 - x + x * S) := by
  obtain ⟨a, b, c, habc⟩ := ThreeSquares.threeSquares83 (S / 8)
  have hS' : a ^ 2 + b ^ 2 + c ^ 2 = S := by rw [habc]; omega
  have hle : ∀ t, t ^ 2 ≤ S → t ≤ x := by
    intro t ht
    by_contra h
    push Not at h
    have : x ^ 2 < t ^ 2 := Nat.pow_lt_pow_left h two_ne_zero
    omega
  have ha := hle a (by rw [← hS']; nlinarith [sq_nonneg b, sq_nonneg c])
  have hb := hle b (by rw [← hS']; nlinarith [sq_nonneg a, sq_nonneg c])
  have hc := hle c (by rw [← hS']; nlinarith [sq_nonneg a, sq_nonneg b])
  have := sumOfAtMost_of_tets [x + a, x - a, x + b, x - b, x + c, x - c] (x ^ 3 - x + x * S) ?_
  · simpa using this
  -- the six values add up to 6·tet x + x·S = x³ − x + x·S
  have e : ((([x + a, x - a, x + b, x - b, x + c, x - c].map tet).sum : ℕ) : ℤ)
      = ((x ^ 3 - x + x * S : ℕ) : ℤ) := by
    have pa := pair_identity x a ha
    have pb := pair_identity x b hb
    have pc := pair_identity x c hc
    have h6 := six_mul_tet_int x
    have hx3 : x ≤ x ^ 3 := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp
      · exact Nat.le_self_pow (by norm_num) x
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast [Nat.cast_sub hx3]
    have pa' : (tet (x + a) : ℤ) + tet (x - a) = 2 * tet x + x * a ^ 2 := by exact_mod_cast pa
    have pb' : (tet (x + b) : ℤ) + tet (x - b) = 2 * tet x + x * b ^ 2 := by exact_mod_cast pb
    have pc' : (tet (x + c) : ℤ) + tet (x - c) = 2 * tet x + x * c ^ 2 := by exact_mod_cast pc
    have hS'' : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 = S := by exact_mod_cast hS'
    linear_combination pa' + pb' + pc' + h6 + (x : ℤ) * hS''
  exact_mod_cast e

/-- Adding a few more tetrahedral numbers: if `n = x³ − x + x·S + R` and `R` is a sum of at most
`r` tetrahedral numbers, then `n` is a sum of at most `6 + r`. -/
theorem six_pairs_add (x S R r : ℕ) (hS : S % 8 = 3) (hSx : S ≤ x ^ 2)
    (hR : SumOfAtMost 3 r R) : SumOfAtMost 3 (6 + r) (x ^ 3 - x + x * S + R) := by
  obtain ⟨l₁, h₁, e₁, s₁⟩ := six_pairs x S hS hSx
  obtain ⟨l₂, h₂, e₂, s₂⟩ := hR
  refine ⟨l₁ ++ l₂, by simp; omega, ?_, by simp [s₁, s₂]⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact e₁ v hv
  · exact e₂ v hv

/-- Concatenating two representations. -/
lemma SumOfAtMost.add' {k r s m n : ℕ} (h₁ : SumOfAtMost k r m) (h₂ : SumOfAtMost k s n) :
    SumOfAtMost k (r + s) (m + n) := by
  obtain ⟨l₁, hl₁, e₁, s₁⟩ := h₁
  obtain ⟨l₂, hl₂, e₂, s₂⟩ := h₂
  refine ⟨l₁ ++ l₂, by simp; omega, ?_, by simp [s₁, s₂]⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact e₁ v hv
  · exact e₂ v hv

end Tetrahedral

#print axioms Tetrahedral.six_pairs_add
