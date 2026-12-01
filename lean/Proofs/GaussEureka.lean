import Mathlib

/-!
# Gauss's Eureka theorem (row 2): every n is a sum of three triangular numbers

Gauss, 1796: "EYPHKA! num = Δ + Δ + Δ".

Mathlib does not contain Legendre's three-square theorem. This file proves, with no
gaps, that Gauss's theorem is *equivalent* to the special case of it that is needed:

  every number of the form 8n + 3 is a sum of three squares.

That special case is stated below as `ThreeSquares83`. It is proved in
`Proofs/ThreeSquares/Main.lean`, which also states the final theorem `gauss_eureka`.
-/

namespace GaussEureka

/-- The m-th triangular number `m(m+1)/2`: 0, 1, 3, 6, 10, … (row 2 of the table, with 0). -/
def T (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Gauss's theorem: every natural number is a sum of three triangular numbers. -/
def Eureka : Prop := ∀ n : ℕ, ∃ x y z : ℕ, T x + T y + T z = n

/-- The needed case of the three-square theorem: every `8n + 3` is a sum of three squares. -/
def ThreeSquares83 : Prop := ∀ n : ℕ, ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 8 * n + 3

/-- The key identity: `8 · T(m) + 1 = (2m + 1)²`. -/
lemma eight_T_add_one (m : ℕ) : 8 * T m + 1 = (2 * m + 1) ^ 2 := by
  unfold T
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self m).two_dvd
  rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
  nlinarith [hk]

/-- A square leaves remainder 1 mod 8 if the number is odd, and 0 or 4 if it is even. -/
lemma sq_mod_eight (a : ℕ) :
    (a ^ 2 % 8 = 1 ∧ a % 2 = 1) ∨ (a ^ 2 % 8 = 0 ∧ a % 2 = 0) ∨ (a ^ 2 % 8 = 4 ∧ a % 2 = 0) := by
  have h := Nat.mod_lt a (show 8 > 0 by norm_num)
  have e : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := Nat.pow_mod a 2 8
  have p : a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num)).symm
  rw [e, p]
  interval_cases a % 8 <;> decide

/-- If `a² + b² + c² = 8n + 3`, then `a`, `b`, `c` are all odd (only 1 + 1 + 1 ≡ 3 mod 8). -/
lemma odd_of_sum_eq {a b c n : ℕ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 8 * n + 3) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  rcases sq_mod_eight a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
  rcases sq_mod_eight b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
  rcases sq_mod_eight c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
  omega

/-- Three squares ⇒ Gauss: from `8n + 3 = a² + b² + c²` (all odd), take `x = (a-1)/2` etc. -/
theorem eureka_of_threeSquares83 (H : ThreeSquares83) : Eureka := by
  intro n
  obtain ⟨a, b, c, h⟩ := H n
  obtain ⟨ha, hb, hc⟩ := odd_of_sum_eq h
  refine ⟨a / 2, b / 2, c / 2, ?_⟩
  have ea := eight_T_add_one (a / 2)
  have eb := eight_T_add_one (b / 2)
  have ec := eight_T_add_one (c / 2)
  rw [show 2 * (a / 2) + 1 = a by omega] at ea
  rw [show 2 * (b / 2) + 1 = b by omega] at eb
  rw [show 2 * (c / 2) + 1 = c by omega] at ec
  omega

/-- Gauss ⇒ three squares: from `n = T x + T y + T z`, `8n + 3 = (2x+1)² + (2y+1)² + (2z+1)²`. -/
theorem threeSquares83_of_eureka (H : Eureka) : ThreeSquares83 := by
  intro n
  obtain ⟨x, y, z, h⟩ := H n
  refine ⟨2 * x + 1, 2 * y + 1, 2 * z + 1, ?_⟩
  have := eight_T_add_one x
  have := eight_T_add_one y
  have := eight_T_add_one z
  omega

/-- Gauss's theorem is exactly the `8n + 3` case of the three-square theorem. -/
theorem eureka_iff : Eureka ↔ ThreeSquares83 :=
  ⟨threeSquares83_of_eureka, eureka_of_threeSquares83⟩

end GaussEureka

#print axioms GaussEureka.eureka_iff
