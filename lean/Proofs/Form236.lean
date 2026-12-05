import Proofs.BoundedSquares

/-!
# The form 2x² + 3y² + 6z² and its seven-term certificate

If `m = A² + B² + C²` and `m % 3 ≠ 1`, permute so that `A ≡ B (mod 2)` and choose signs with
`A − B + C ≡ 0 (mod 3)`. Then `x = (A+B)/2`, `y = (A−B+C)/3`, `z = (A−B−2C)/6` are integers and
`m = 2x² + 3y² + 6z²` (the three numerator rows are orthogonal with squared lengths 2, 3, 6).

If moreover `m ≤ 8h²` then `|x| ≤ 2h`, `|y| ≤ 3h`, `|z| ≤ 6h` automatically, so with pairs centred at
`2h, 3h, 6h`:  `n = Q(w) + 2Q(2h) + 2Q(3h) + 2Q(6h) + h·m` is a sum of at most seven tetrahedral numbers.
-/

namespace Tetrahedral

open Simplex

lemma sign_fix236 : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 + c ^ 2 ≠ 1 →
    ∃ s t : ZMod 3, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ a - s * b + t * c = 0 := by
  decide

/-- Core change of variables, assuming the parity normalisation `A ≡ B (mod 2)`. -/
lemma rep236_of_parity (A B C m : ℤ) (hm : A ^ 2 + B ^ 2 + C ^ 2 = m) (h3 : m % 3 ≠ 1)
    (hpar : (A - B) % 2 = 0) : ∃ x y z : ℤ, 2 * x ^ 2 + 3 * y ^ 2 + 6 * z ^ 2 = m := by
  have hz : ((A : ZMod 3)) ^ 2 + (B : ZMod 3) ^ 2 + (C : ZMod 3) ^ 2 ≠ 1 := by
    intro hcon
    have : ((m : ℤ) : ZMod 3) = 1 := by rw [← hm]; push_cast; exact hcon
    have h' : ((m - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [this]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    omega
  obtain ⟨s, t, hs, ht, hst⟩ := sign_fix236 _ _ _ hz
  obtain ⟨S, hS1, hS⟩ : ∃ S : ℤ, (S = 1 ∨ S = -1) ∧ ((S : ZMod 3) = s) := by
    rcases hs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℤ, (T = 1 ∨ T = -1) ∧ ((T : ZMod 3) = t) := by
    rcases ht with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  have hbsq : (S * B) ^ 2 = B ^ 2 := by rcases hS1 with h | h <;> simp [h]
  have hcsq : (T * C) ^ 2 = C ^ 2 := by rcases hT1 with h | h <;> simp [h]
  have h3d : (3 : ℤ) ∣ A - S * B + T * C := by
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - S * B + T * C) 3).mp
      (by push_cast; rw [hS, hT]; exact hst)
    exact_mod_cast h'
  have h2d : (2 : ℤ) ∣ A + S * B := by
    rcases hS1 with h | h <;> subst h <;> omega
  obtain ⟨y, hy⟩ := h3d
  obtain ⟨x, hx⟩ := h2d
  -- 6 ∣ A − SB − 2TC
  have h6 : (6 : ℤ) ∣ A - S * B - 2 * (T * C) := by
    have e2 : (2 : ℤ) ∣ A - S * B - 2 * (T * C) := by
      rcases hS1 with h | h <;> subst h <;> omega
    have e3 : (3 : ℤ) ∣ A - S * B - 2 * (T * C) := ⟨y - T * C, by linarith⟩
    omega
  obtain ⟨z, hz6⟩ := h6
  refine ⟨x, y, z, ?_⟩
  have key : 6 * (2 * x ^ 2 + 3 * y ^ 2 + 6 * z ^ 2)
      = 6 * (A ^ 2 + (S * B) ^ 2 + (T * C) ^ 2) := by
    have q : 6 * (2 * x ^ 2 + 3 * y ^ 2 + 6 * z ^ 2)
        = 3 * (2 * x) ^ 2 + 2 * (3 * y) ^ 2 + (6 * z) ^ 2 := by ring
    rw [q, ← hx, ← hy, ← hz6]; ring
  rw [hbsq, hcsq, hm] at key
  linarith

/-- **(2,3,6) change of variables.** -/
theorem rep236 (A B C m : ℤ) (hm : A ^ 2 + B ^ 2 + C ^ 2 = m) (h3 : m % 3 ≠ 1) :
    ∃ x y z : ℤ, 2 * x ^ 2 + 3 * y ^ 2 + 6 * z ^ 2 = m := by
  by_cases h1 : (A - B) % 2 = 0
  · exact rep236_of_parity A B C m hm h3 h1
  by_cases h2 : (A - C) % 2 = 0
  · exact rep236_of_parity A C B m (by rw [← hm]; ring) h3 h2
  · exact rep236_of_parity B C A m (by rw [← hm]; ring) h3 (by omega)

lemma natAbs_le_of_sq (x : ℤ) (H : ℕ) (h : x ^ 2 ≤ (H : ℤ) ^ 2) : x.natAbs ≤ H := by
  have := (Int.natAbs_le_iff_sq_le (a := x) (b := (H : ℤ))).mpr h
  simpa using this

/-- **Seven-term certificate for (2,3,6).** `n = Q(w) + 2Q(2h) + 2Q(3h) + 2Q(6h) + h·m` with `m` a sum
of three squares, `m % 3 ≠ 1`, `m ≤ 8h²`. -/
theorem seven_of_236 (n h w m : ℕ) (A B C : ℤ) (hm : A ^ 2 + B ^ 2 + C ^ 2 = (m : ℤ))
    (h3 : m % 3 ≠ 1) (hb : m ≤ 8 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (2 * h + 1).choose 3 + 2 * (3 * h + 1).choose 3
      + 2 * (6 * h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz⟩ := rep236 A B C (m : ℤ) hm (by omega)
  have hm8 : (m : ℤ) ≤ 8 * (h : ℤ) ^ 2 := by exact_mod_cast hb
  have bx : x.natAbs ≤ 2 * h := natAbs_le_of_sq x (2 * h)
    (by push_cast; nlinarith [sq_nonneg y, sq_nonneg z])
  have by' : y.natAbs ≤ 3 * h := natAbs_le_of_sq y (3 * h)
    (by push_cast; nlinarith [sq_nonneg x, sq_nonneg z])
  have bz : z.natAbs ≤ 6 * h := natAbs_le_of_sq z (6 * h)
    (by push_cast; nlinarith [sq_nonneg x, sq_nonneg y])
  refine seven_of_three_centres n (2 * h) (3 * h) (6 * h) w x.natAbs y.natAbs z.natAbs bx by' bz ?_
  have hsq' : 2 * h * x.natAbs ^ 2 + 3 * h * y.natAbs ^ 2 + 6 * h * z.natAbs ^ 2 = h * m := by
    have e : ((2 * h * x.natAbs ^ 2 + 3 * h * y.natAbs ^ 2 + 6 * h * z.natAbs ^ 2 : ℕ) : ℤ)
        = ((h * m : ℕ) : ℤ) := by
      push_cast [Int.natCast_natAbs, sq_abs]; rw [← hxyz]; ring
    exact_mod_cast e
  rw [hn, ← hsq']; ring

/-- Unconditional instance: `m ≡ 3 (mod 8)` (three squares via the repository's theorem). -/
theorem seven_of_236_mod8 (n h w m : ℕ) (h8 : m % 8 = 3) (h3 : m % 3 ≠ 1) (hb : m ≤ 8 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (2 * h + 1).choose 3 + 2 * (3 * h + 1).choose 3
      + 2 * (6 * h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n := by
  obtain ⟨a, b, c, habc⟩ := ThreeSquares.three_sq_of_mod_eight m h8
  exact seven_of_236 n h w m a b c (by exact_mod_cast habc) h3 hb hn

end Tetrahedral

#print axioms Tetrahedral.rep236
#print axioms Tetrahedral.seven_of_236
#print axioms Tetrahedral.seven_of_236_mod8
