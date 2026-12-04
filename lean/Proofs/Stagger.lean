import Proofs.BlockCert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Staggered pair centres: a seven-term reduction

Write `Q(x) = C(x+1, 3)` (the `x`-th tetrahedral number, `Q(0) = Q(1) = 0`).

* `pair_choose`: for `u ≤ h`, `Q(h+u) + Q(h−u) = 2Q(h) + h·u²`.
* `seven_of_centres`: two pairs centred at `r` and one at `c` give
  `n = Q(w) + 4Q(r) + 2Q(c) + r(x² + y²) + c·z²  (x, y ≤ r, z ≤ c)  ⇒  n` is a sum of ≤ 7.
* Closed forms: `4Q(r) + 2Q(r+1) = r²(r+1)` and `4Q(s+1) + 2Q(s) = (s+1)²·s`.
* `seven_of_stagger_plus` / `seven_of_stagger_minus`: the staggered forms
  `n = Q(w) + r²(r+1) + r(x²+y²) + (r+1)z²` and `n = Q(w) + r²(r−1) + r(x²+y²) + (r−1)z²`.
-/

namespace Tetrahedral

open Simplex

/-- `6·C(m+1, 3) = (m+1)·m·(m−1)` over `ℤ`, for every `m`. -/
lemma six_choose3 (m : ℕ) : (6 : ℤ) * ((m + 1).choose 3 : ℕ) = ((m : ℤ) + 1) * m * (m - 1) := by
  rcases m with _ | k
  · simp [Nat.choose_eq_zero_of_lt (show 1 < 3 by norm_num)]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (k + 1 + 1) 3
    have hd : (k + 1 + 1).descFactorial 3 = (k + 2) * (k + 1) * k := by
      simp [Nat.descFactorial_succ]; ring
    rw [hd] at h
    have h6 : (3 : ℕ).factorial = 6 := by decide
    rw [h6] at h
    have : ((6 * (k + 1 + 1).choose 3 : ℕ) : ℤ) = ((k + 2) * (k + 1) * k : ℕ) := by rw [h]
    push_cast at this ⊢
    linear_combination this

/-- The pair identity `Q(h+u) + Q(h−u) = 2Q(h) + h·u²` (with `Q(x) = C(x+1,3)`), for `u ≤ h`. -/
lemma pair_choose (h u : ℕ) (hu : u ≤ h) :
    (h + u + 1).choose 3 + (h - u + 1).choose 3 = 2 * (h + 1).choose 3 + h * u ^ 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, h = u + t := ⟨h - u, by omega⟩
  have e1 := six_choose3 (u + t + u)
  have e2 := six_choose3 t
  have e3 := six_choose3 (u + t)
  rw [show u + t - u = t by omega]
  have key : (6 : ℤ) * (((u + t + u + 1).choose 3 + (t + 1).choose 3 : ℕ) : ℤ)
      = 6 * ((2 * (u + t + 1).choose 3 + (u + t) * u ^ 2 : ℕ) : ℤ) := by
    push_cast at e1 e2 e3 ⊢
    linear_combination e1 + e2 - 2 * e3
  have := (mul_right_inj' (by norm_num : (6 : ℤ) ≠ 0)).mp key
  exact_mod_cast this

lemma one_choose (j : ℕ) : SumOfAtMost 3 1 (j.choose 3) := by
  have := tv_one j; rwa [tv_eq] at this

/-- **Three pairs and a free term.** Pairs centred at `r, r, c` with offsets `x, y ≤ r`, `z ≤ c`. -/
theorem seven_of_centres (n r c w x y z : ℕ) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ c)
    (hn : n = (w + 1).choose 3 + 4 * (r + 1).choose 3 + 2 * (c + 1).choose 3
      + r * (x ^ 2 + y ^ 2) + c * z ^ 2) : SumOfAtMost 3 7 n := by
  have px := pair_choose r x hx
  have py := pair_choose r y hy
  have pz := pair_choose c z hz
  have hsum : n = (w + 1).choose 3 + ((r + x + 1).choose 3 + (r - x + 1).choose 3)
      + ((r + y + 1).choose 3 + (r - y + 1).choose 3)
      + ((c + z + 1).choose 3 + (c - z + 1).choose 3) := by
    rw [px, py, pz, hn]; ring
  rw [hsum]
  have two : ∀ a b : ℕ, SumOfAtMost 3 2 (a.choose 3 + b.choose 3) :=
    fun a b => SumOfAtMost.add'' (one_choose a) (one_choose b)
  exact SumOfAtMost.add'' (SumOfAtMost.add'' (SumOfAtMost.add'' (one_choose _) (two _ _))
    (two _ _)) (two _ _)

/-- `4Q(r) + 2Q(r+1) = r²(r+1)`. -/
lemma C_plus (r : ℕ) : 4 * (r + 1).choose 3 + 2 * (r + 1 + 1).choose 3 = r ^ 2 * (r + 1) := by
  have e1 := six_choose3 r
  have e2 := six_choose3 (r + 1)
  have key : (6 : ℤ) * ((4 * (r + 1).choose 3 + 2 * (r + 1 + 1).choose 3 : ℕ) : ℤ)
      = 6 * ((r ^ 2 * (r + 1) : ℕ) : ℤ) := by
    push_cast at e1 e2 ⊢; linear_combination 4 * e1 + 2 * e2
  exact_mod_cast (mul_right_inj' (by norm_num : (6 : ℤ) ≠ 0)).mp key

/-- `4Q(s+1) + 2Q(s) = (s+1)²·s`. -/
lemma C_minus (s : ℕ) : 4 * (s + 1 + 1).choose 3 + 2 * (s + 1).choose 3 = (s + 1) ^ 2 * s := by
  have e1 := six_choose3 (s + 1)
  have e2 := six_choose3 s
  have key : (6 : ℤ) * ((4 * (s + 1 + 1).choose 3 + 2 * (s + 1).choose 3 : ℕ) : ℤ)
      = 6 * (((s + 1) ^ 2 * s : ℕ) : ℤ) := by
    push_cast at e1 e2 ⊢; linear_combination 4 * e1 + 2 * e2
  exact_mod_cast (mul_right_inj' (by norm_num : (6 : ℤ) ≠ 0)).mp key

/-- **Staggered centres `r, r, r+1`.** `n = Q(w) + r²(r+1) + r(x²+y²) + (r+1)z²`. -/
theorem seven_of_stagger_plus (n r w x y z : ℕ) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ r + 1)
    (hn : n = (w + 1).choose 3 + r ^ 2 * (r + 1) + r * (x ^ 2 + y ^ 2) + (r + 1) * z ^ 2) :
    SumOfAtMost 3 7 n :=
  seven_of_centres n r (r + 1) w x y z hx hy hz (by rw [hn, ← C_plus r]; ring)

/-- **Staggered centres `s+1, s+1, s`.** `n = Q(w) + (s+1)²s + (s+1)(x²+y²) + s·z²`. -/
theorem seven_of_stagger_minus (n s w x y z : ℕ) (hx : x ≤ s + 1) (hy : y ≤ s + 1) (hz : z ≤ s)
    (hn : n = (w + 1).choose 3 + (s + 1) ^ 2 * s + (s + 1) * (x ^ 2 + y ^ 2) + s * z ^ 2) :
    SumOfAtMost 3 7 n :=
  seven_of_centres n (s + 1) s w x y z hx hy hz (by rw [hn, ← C_minus s]; ring)

end Tetrahedral

#print axioms Tetrahedral.seven_of_stagger_plus
#print axioms Tetrahedral.seven_of_stagger_minus

namespace Tetrahedral

open Simplex

/-- **Three free terms.** `n = Q(u) + Q(v) + Q(w) + 4Q(r) + r(x²+y²)` with `x, y ≤ r` (and arbitrary
`u, v, w ≥ 0`, no parity condition) is a sum of at most seven tetrahedral numbers. -/
theorem seven_of_three_free (n r u v w x y : ℕ) (hx : x ≤ r) (hy : y ≤ r)
    (hn : n = (u + 1).choose 3 + (v + 1).choose 3 + (w + 1).choose 3 + 4 * (r + 1).choose 3
      + r * (x ^ 2 + y ^ 2)) : SumOfAtMost 3 7 n := by
  have px := pair_choose r x hx
  have py := pair_choose r y hy
  have hsum : n = ((u + 1).choose 3 + (v + 1).choose 3 + (w + 1).choose 3)
      + ((r + x + 1).choose 3 + (r - x + 1).choose 3)
      + ((r + y + 1).choose 3 + (r - y + 1).choose 3) := by
    rw [px, py, hn]; ring
  rw [hsum]
  have two : ∀ a b : ℕ, SumOfAtMost 3 2 (a.choose 3 + b.choose 3) :=
    fun a b => SumOfAtMost.add'' (one_choose a) (one_choose b)
  have three : SumOfAtMost 3 3 ((u + 1).choose 3 + (v + 1).choose 3 + (w + 1).choose 3) :=
    SumOfAtMost.add'' (two _ _) (one_choose _)
  exact SumOfAtMost.add'' (SumOfAtMost.add'' three (two _ _)) (two _ _)

/-- The free-centre form is the special case `u = c + z`, `v = c − z` (`z ≤ c`). -/
theorem seven_of_centres' (n r c w x y z : ℕ) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ c)
    (hn : n = (w + 1).choose 3 + 4 * (r + 1).choose 3 + 2 * (c + 1).choose 3
      + r * (x ^ 2 + y ^ 2) + c * z ^ 2) : SumOfAtMost 3 7 n :=
  seven_of_three_free n r (c + z) (c - z) w x y hx hy (by have pz := pair_choose c z hz; rw [hn]; linarith)

end Tetrahedral

#print axioms Tetrahedral.seven_of_three_free
#print axioms Tetrahedral.seven_of_centres'

namespace Tetrahedral

open Simplex

/-- **Three arbitrary centres** (the coupled-centre / ternary-form construction):
`n = Q(w) + 2Q(A) + 2Q(B) + 2Q(C) + A x² + B y² + C z²` with `x ≤ A, y ≤ B, z ≤ C`
is a sum of at most seven tetrahedral numbers (`Q(t) = C(t+1,3)`). With `A, B, C = c₁jH, c₂jH, c₃jH`
this is `n = Q(w) + C₀ + jH·(c₁x² + c₂y² + c₃z²)`. -/
theorem seven_of_three_centres (n A B C w x y z : ℕ) (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (hn : n = (w + 1).choose 3 + 2 * (A + 1).choose 3 + 2 * (B + 1).choose 3 + 2 * (C + 1).choose 3
      + A * x ^ 2 + B * y ^ 2 + C * z ^ 2) : SumOfAtMost 3 7 n := by
  have px := pair_choose A x hx
  have py := pair_choose B y hy
  have pz := pair_choose C z hz
  have hsum : n = (w + 1).choose 3 + ((A + x + 1).choose 3 + (A - x + 1).choose 3)
      + ((B + y + 1).choose 3 + (B - y + 1).choose 3)
      + ((C + z + 1).choose 3 + (C - z + 1).choose 3) := by
    rw [px, py, pz, hn]; ring
  rw [hsum]
  have two : ∀ a b : ℕ, SumOfAtMost 3 2 (a.choose 3 + b.choose 3) :=
    fun a b => SumOfAtMost.add'' (one_choose a) (one_choose b)
  exact SumOfAtMost.add'' (SumOfAtMost.add'' (SumOfAtMost.add'' (one_choose _) (two _ _))
    (two _ _)) (two _ _)

/-- Dyadic root uniqueness: `Q(2s) − Q(2t) = (s − t)(4(s²+st+t²) − 1)/3`, with an odd second factor. -/
lemma Q_even_diff (s t : ℤ) :
    ((2 * s) ^ 3 - 2 * s) - ((2 * t) ^ 3 - 2 * t) = 2 * (s - t) * (4 * (s ^ 2 + s * t + t ^ 2) - 1) := by
  ring

/-- Comb step: `6(Q(w+2h) − Q(w)) = 2h(3w² + 6wh + 4h² − 1)`; for even `w` the bracket is odd. -/
lemma Q_comb_step (w h : ℤ) :
    ((w + 2 * h) ^ 3 - (w + 2 * h)) - (w ^ 3 - w) = 2 * h * (3 * w ^ 2 + 6 * w * h + 4 * h ^ 2 - 1) := by
  ring

end Tetrahedral

#print axioms Tetrahedral.seven_of_three_centres
