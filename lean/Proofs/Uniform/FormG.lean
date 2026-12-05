import Proofs.Uniform.FixedForms

/-!
# The form `G = x² + y² + 5z²` and two all-scale fixed-form rules

* `G_iff`: `m = x² + y² + 5z²` (integers) iff `5m` is a sum of three integer squares.
  Forward: `5(x²+y²+5z²) = (2x+y)² + (x−2y)² + (5z)²`. Backward: modulo 5 one coordinate of
  `A² + B² + C² = 5m` vanishes and the other two satisfy `A ≡ ±2B`; then
  `x = (2A+B)/5`, `y = (A−2B)/5`, `z = C/5`.
* `G_rep`: Legendre for `5m` gives a representation by `G`.
* `six_rule_v12`: `m = s − 215D² + 5`, `0 ≤ m ≤ 8D²`, `m ≡ 7 (mod 8)` ⇒ `D·s` is a sum of six.
* `six_rule_v16`: `m = s − 285D² + 5`, `0 ≤ m ≤ D²`, `3 ∣ m`, `5m ≠ 4^e(8l+7)` ⇒ six;
  `six_rule_v16_mod24`: the subprogression `m ≡ 6 (mod 24)` needs no exception test.
-/

namespace Tetrahedral

open Simplex

lemma five_mul_G (x y z : ℤ) :
    5 * (x ^ 2 + y ^ 2 + 5 * z ^ 2) = (2 * x + y) ^ 2 + (x - 2 * y) ^ 2 + (5 * z) ^ 2 := by ring

lemma zmod5_triple : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
    (c = 0 ∧ ((2 * a + b = 0 ∧ a - 2 * b = 0) ∨ (2 * (-a) + b = 0 ∧ (-a) - 2 * b = 0))) ∨
    (b = 0 ∧ ((2 * a + c = 0 ∧ a - 2 * c = 0) ∨ (2 * (-a) + c = 0 ∧ (-a) - 2 * c = 0))) ∨
    (a = 0 ∧ ((2 * b + c = 0 ∧ b - 2 * c = 0) ∨ (2 * (-b) + c = 0 ∧ (-b) - 2 * c = 0))) := by
  decide

lemma dvd_of_zmod {n : ℕ} [NeZero n] (t : ℤ) (h : (t : ZMod n) = 0) : (n : ℤ) ∣ t :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t n).mp h

lemma G_of_pair (A B C m : ℤ) (h : A ^ 2 + B ^ 2 + C ^ 2 = 5 * m) (hC : ((C : ℤ) : ZMod 5) = 0)
    (h1 : ((2 * A + B : ℤ) : ZMod 5) = 0) (h2 : ((A - 2 * B : ℤ) : ZMod 5) = 0) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 5 * z ^ 2 = m := by
  obtain ⟨p, hp⟩ := dvd_of_zmod _ h1
  obtain ⟨q, hq⟩ := dvd_of_zmod _ h2
  obtain ⟨r, hr⟩ := dvd_of_zmod _ hC
  refine ⟨p, q, r, ?_⟩
  push_cast at hp hq hr
  have e : (25 : ℤ) * (p ^ 2 + q ^ 2 + 5 * r ^ 2) = 25 * m := by
    have e1 : (5 * p) ^ 2 + (5 * q) ^ 2 + 5 * (5 * r) ^ 2 = 5 * (A ^ 2 + B ^ 2 + C ^ 2) := by
      rw [← hp, ← hq, ← hr]; ring
    linear_combination e1 + 5 * h
  exact mul_left_cancel₀ (by norm_num) e

/-- **`G` and three squares.** -/
theorem G_iff (m : ℤ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + 5 * z ^ 2 = m) ↔ ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 5 * m := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨2 * x + y, x - 2 * y, 5 * z, by rw [← h]; ring⟩
  · rintro ⟨A, B, C, h⟩
    have h5 : ((A : ℤ) : ZMod 5) ^ 2 + ((B : ℤ) : ZMod 5) ^ 2 + ((C : ℤ) : ZMod 5) ^ 2 = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod 5) h
      push_cast at this; rw [this, show (5 : ZMod 5) = 0 from rfl, zero_mul]
    rcases zmod5_triple _ _ _ h5 with ⟨hc, ⟨p1, p2⟩ | ⟨p1, p2⟩⟩ | ⟨hb, ⟨p1, p2⟩ | ⟨p1, p2⟩⟩ |
        ⟨ha, ⟨p1, p2⟩ | ⟨p1, p2⟩⟩
    · exact G_of_pair A B C m h hc (by push_cast; exact p1) (by push_cast; exact p2)
    · exact G_of_pair (-A) B C m (by rw [← h]; ring) hc (by push_cast; exact p1) (by push_cast; exact p2)
    · exact G_of_pair A C B m (by rw [← h]; ring) hb (by push_cast; exact p1) (by push_cast; exact p2)
    · exact G_of_pair (-A) C B m (by rw [← h]; ring) hb (by push_cast; exact p1) (by push_cast; exact p2)
    · exact G_of_pair B C A m (by rw [← h]; ring) ha (by push_cast; exact p1) (by push_cast; exact p2)
    · exact G_of_pair (-B) C A m (by rw [← h]; ring) ha (by push_cast; exact p1) (by push_cast; exact p2)

/-- **Representation by `G`** whenever `5m` avoids `4^e(8l+7)` (Legendre). -/
theorem G_rep (m : ℕ) (hm : ∀ e l : ℕ, 5 * m ≠ 4 ^ e * (8 * l + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 5 * z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre (5 * m) hm
  exact (G_iff m).mpr ⟨a, b, c, by exact_mod_cast h⟩

lemma notExc_of_mod8_G (N : ℕ) (h : N % 8 = 3 ∨ N % 8 = 6 ∨ N % 8 = 1 ∨ N % 8 = 2 ∨ N % 8 = 5) :
    ∀ e l : ℕ, N ≠ 4 ^ e * (8 * l + 7) := by
  intro e l he
  rcases e with _ | e
  · simp at he; omega
  · have : 4 ∣ N := ⟨4 ^ e * (8 * l + 7), by rw [he, pow_succ]; ring⟩
    omega

/-- Generic wrapper: an integral representation inside the automatic cap. -/
theorem six_of_rep (q v w s : ℕ) (X Y Z : ℤ) (hvw : v + w = 20) (hw : 0 < w)
    (hA : 4 * ((s : ℤ) - 5 * ((20 * q : ℤ) ^ 2 - 1 + 2 * ((q : ℤ) * v) ^ 2))
      = (20 + (v : ℤ)) * X ^ 2 + 20 * Y ^ 2 + (w : ℤ) * Z ^ 2)
    (hcap : (20 + (v : ℤ)) * X ^ 2 + 20 * Y ^ 2 + (w : ℤ) * Z ^ 2 ≤ (w : ℤ) ^ 3 * (q : ℤ) ^ 2) :
    SumOfAtMost 3 6 ((4 * q) * s) := by
  have sx : ((X.natAbs : ℕ) : ℤ) ^ 2 = X ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have sy : ((Y.natAbs : ℕ) : ℤ) ^ 2 = Y ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have sz : ((Z.natAbs : ℕ) : ℤ) ^ 2 = Z ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  set A := (20 + v) * X.natAbs ^ 2 + 20 * Y.natAbs ^ 2 + w * Z.natAbs ^ 2 with hAdef
  have hAz : (A : ℤ) = (20 + (v : ℤ)) * X ^ 2 + 20 * Y ^ 2 + (w : ℤ) * Z ^ 2 := by
    rw [hAdef]; push_cast; rw [sq_abs, sq_abs, sq_abs]
  have hcapN : A ≤ w ^ 3 * q ^ 2 := by
    have : (A : ℤ) ≤ ((w ^ 3 * q ^ 2 : ℕ) : ℤ) := by rw [hAz]; push_cast; exact hcap
    exact_mod_cast this
  obtain ⟨b1, b2, b3⟩ := fixedDirect_bounds q v w _ _ _ A hvw hw rfl hcapN
  rw [mul_comm]
  refine six_of_fixedDirect q v s _ _ _ ⟨by omega, b1, b2, b3, ?_⟩
  have hw' : (w : ℤ) = 20 - v := by omega
  rw [sx, sy, sz, ← hw']; exact hA

lemma zmod8_v12 : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + 5 * z ^ 2 = 7 →
    (x - y = 0 ∨ x - y = 4) ∨ (x + y = 0 ∨ x + y = 4) := by decide

lemma four_dvd_of_zmod8 (t : ℤ) (h : (t : ZMod 8) = 0 ∨ (t : ZMod 8) = 4) : 4 ∣ t := by
  rcases h with h | h
  · obtain ⟨c, hc⟩ := dvd_of_zmod t h; exact ⟨2 * c, by push_cast at hc; omega⟩
  · have h' : ((t - 4 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h]; rfl
    obtain ⟨c, hc⟩ := dvd_of_zmod _ h'; exact ⟨2 * c + 1, by push_cast at hc; omega⟩

/-- `m ≡ 7 (mod 8)`, `m = x² + y² + 5z²` ⇒ `m = 8X² + 5Y² + 2Z²`. -/
lemma v12_form (m : ℤ) (x y z : ℤ) (h : x ^ 2 + y ^ 2 + 5 * z ^ 2 = m) (h7 : m % 8 = 7) :
    ∃ X Y Z : ℤ, 8 * X ^ 2 + 5 * Y ^ 2 + 2 * Z ^ 2 = m := by
  have h8 : ((x : ZMod 8)) ^ 2 + (y : ZMod 8) ^ 2 + 5 * (z : ZMod 8) ^ 2 = 7 := by
    have := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at this; rw [this]
    have : m = 7 + 8 * (m / 8) := by omega
    rw [this]; push_cast; rw [show (8 : ZMod 8) = 0 from rfl]; ring
  rcases zmod8_v12 _ _ _ h8 with hd | hs
  · obtain ⟨X, hX⟩ := four_dvd_of_zmod8 (x - y) (by push_cast; exact hd)
    exact ⟨X, z, 2 * X + y, by
      rw [← h]; have hx : x = y + 4 * X := by linarith
      subst hx; ring⟩
  · obtain ⟨X, hX⟩ := four_dvd_of_zmod8 (x + y) (by push_cast; exact hs)
    exact ⟨X, z, 2 * X - y, by
      rw [← h]; have hx : x = 4 * X - y := by linarith
      subst hx; ring⟩

/-- **Rule v = 12** (all scales `D = 4q`). -/
theorem six_rule_v12 (q s : ℕ) (hlo : 215 * (4 * q) ^ 2 ≤ s + 5) (hcap : s + 5 ≤ 223 * (4 * q) ^ 2)
    (h7 : (s + 5 - 215 * (4 * q) ^ 2) % 8 = 7) : SumOfAtMost 3 6 ((4 * q) * s) := by
  set m := s + 5 - 215 * (4 * q) ^ 2 with hm
  obtain ⟨x, y, z, hG⟩ := G_rep m (notExc_of_mod8_G _ (by omega))
  obtain ⟨X, Y, Z, hXYZ⟩ := v12_form m x y z hG (by omega)
  have hmz : (m : ℤ) = s + 5 - 3440 * (q : ℤ) ^ 2 := by
    rw [hm]; push_cast [show 215 * (4 * q) ^ 2 ≤ s + 5 from hlo]; ring
  have hmc : (m : ℤ) ≤ 128 * (q : ℤ) ^ 2 := by
    have : m ≤ 8 * (4 * q) ^ 2 := by omega
    have := (Nat.cast_le (α := ℤ)).mpr this; push_cast at this; linarith
  refine six_of_rep q 12 8 s X Y Z (by norm_num) (by norm_num) ?_ ?_
  · push_cast; linear_combination -4 * hmz - 4 * hXYZ
  · push_cast; nlinarith [hXYZ, hmc]

lemma zmod3_v16 : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 + 5 * z ^ 2 = 0 → x = 0 ∨ y = 0 := by decide

/-- `3 ∣ m`, `m = x² + y² + 5z²` ⇒ `m = 9X² + 5Y² + Z²`. -/
lemma v16_form (m x y z : ℤ) (h : x ^ 2 + y ^ 2 + 5 * z ^ 2 = m) (h3 : 3 ∣ m) :
    ∃ X Y Z : ℤ, 9 * X ^ 2 + 5 * Y ^ 2 + Z ^ 2 = m := by
  obtain ⟨c, hc⟩ := h3
  have h0 : ((x : ZMod 3)) ^ 2 + (y : ZMod 3) ^ 2 + 5 * (z : ZMod 3) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this; rw [this, hc]; push_cast; rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
  rcases zmod3_v16 _ _ _ h0 with hx | hy
  · obtain ⟨X, hX⟩ := dvd_of_zmod x hx
    exact ⟨X, z, y, by rw [← h, hX]; push_cast; ring⟩
  · obtain ⟨Y, hY⟩ := dvd_of_zmod y hy
    exact ⟨Y, z, x, by rw [← h, hY]; push_cast; ring⟩

/-- **Rule v = 16** (all scales `D = 4q`). -/
theorem six_rule_v16 (q s : ℕ) (hlo : 285 * (4 * q) ^ 2 ≤ s + 5) (hcap : s + 5 ≤ 286 * (4 * q) ^ 2)
    (h3 : 3 ∣ s + 5 - 285 * (4 * q) ^ 2)
    (hne : ∀ e l : ℕ, 5 * (s + 5 - 285 * (4 * q) ^ 2) ≠ 4 ^ e * (8 * l + 7)) :
    SumOfAtMost 3 6 ((4 * q) * s) := by
  set m := s + 5 - 285 * (4 * q) ^ 2 with hm
  obtain ⟨x, y, z, hG⟩ := G_rep m hne
  obtain ⟨X, Y, Z, hXYZ⟩ := v16_form m x y z hG (by exact_mod_cast Int.natCast_dvd_natCast.mpr h3)
  have hmz : (m : ℤ) = s + 5 - 4560 * (q : ℤ) ^ 2 := by
    rw [hm]; push_cast [show 285 * (4 * q) ^ 2 ≤ s + 5 from hlo]; ring
  have hmc : (m : ℤ) ≤ 16 * (q : ℤ) ^ 2 := by
    have : m ≤ (4 * q) ^ 2 := by omega
    have := (Nat.cast_le (α := ℤ)).mpr this; push_cast at this; linarith
  refine six_of_rep q 16 4 s X Y Z (by norm_num) (by norm_num) ?_ ?_
  · push_cast; linear_combination -4 * hmz - 4 * hXYZ
  · push_cast; nlinarith [hXYZ, hmc]

/-- The subprogression `m ≡ 6 (mod 24)` of rule v = 16. -/
theorem six_rule_v16_mod24 (q s : ℕ) (hlo : 285 * (4 * q) ^ 2 ≤ s + 5)
    (hcap : s + 5 ≤ 286 * (4 * q) ^ 2) (h24 : (s + 5 - 285 * (4 * q) ^ 2) % 24 = 6) :
    SumOfAtMost 3 6 ((4 * q) * s) :=
  six_rule_v16 q s hlo hcap (by omega) (notExc_of_mod8_G _ (by omega))

/-- Regressions at `D = 32` (`n = D·s ≡ 2 (mod 5)` in both). -/
theorem six_rule_v12_regression : SumOfAtMost 3 6 ((4 * 8) * 220186) :=
  six_rule_v12 8 220186 (by norm_num) (by norm_num) (by norm_num)

theorem six_rule_v16_regression : SumOfAtMost 3 6 ((4 * 8) * 291841) :=
  six_rule_v16_mod24 8 291841 (by norm_num) (by norm_num) (by norm_num)

end Tetrahedral
