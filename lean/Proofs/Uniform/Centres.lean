import Proofs.Uniform.FormG

/-!
# General three-centre rules: centres `c₁H, c₂H, c₃H`

`six_of_centres`: `r = 2Q(c₁H) + 2Q(c₂H) + 2Q(c₃H) + H(c₁X₁² + c₂X₂² + c₃X₃²)` with `|Xᵢ| ≤ cᵢH`
is a sum of six tetrahedral numbers (three pair identities).

* `rep_455`: `4 ∣ m`, `m mod 5 ∈ {0,1,4}`, `m ≠ 4^e(8l+7)` ⇒ `m = 4X² + 5Y² + 5Z²`.
* `six_rule_455`: centres `(4H, 5H, 5H)`, `3r + 14H = 314H³ + 3Hm`, `m ≤ 64H²`.
* `rep_225`: `m ≡ 7 (mod 8)` ⇒ `m = 2X² + 2Y² + 5Z²` (from `G_rep`).
* `six_rule_225`: centres `(2H, 2H, 5H)`, `3r + 9H = 141H³ + 3Hm`, `m ≤ 8H²`.
-/

namespace Tetrahedral

open Simplex

/-- **General three-centre certificate.** -/
theorem six_of_centres (r H c1 c2 c3 : ℕ) (X1 X2 X3 : ℤ)
    (h1 : X1.natAbs ≤ c1 * H) (h2 : X2.natAbs ≤ c2 * H) (h3 : X3.natAbs ≤ c3 * H)
    (hr : 3 * (r : ℤ) = ((c1 * H : ℤ) ^ 3 - c1 * H) + ((c2 * H : ℤ) ^ 3 - c2 * H) + ((c3 * H : ℤ) ^ 3 - c3 * H)
      + 3 * H * (c1 * X1 ^ 2 + c2 * X2 ^ 2 + c3 * X3 ^ 2)) :
    SumOfAtMost 3 6 r := by
  have p1 := pair_choose (c1 * H) X1.natAbs h1
  have p2 := pair_choose (c2 * H) X2.natAbs h2
  have p3 := pair_choose (c3 * H) X3.natAbs h3
  have s1 : ((X1.natAbs : ℕ) : ℤ) ^ 2 = X1 ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have s2 : ((X2.natAbs : ℕ) : ℤ) ^ 2 = X2 ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have s3 : ((X3.natAbs : ℕ) : ℤ) ^ 2 = X3 ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have t1 := six_mul_tet_int (c1 * H)
  have t2 := six_mul_tet_int (c2 * H)
  have t3 := six_mul_tet_int (c3 * H)
  have q1 : (((c1 * H + X1.natAbs + 1).choose 3 + (c1 * H - X1.natAbs + 1).choose 3 : ℕ) : ℤ)
      = 2 * (tet (c1 * H) : ℤ) + (c1 * H : ℤ) * X1 ^ 2 := by
    rw [p1]; push_cast; rw [sq_abs]; simp [tet]
  have q2 : (((c2 * H + X2.natAbs + 1).choose 3 + (c2 * H - X2.natAbs + 1).choose 3 : ℕ) : ℤ)
      = 2 * (tet (c2 * H) : ℤ) + (c2 * H : ℤ) * X2 ^ 2 := by
    rw [p2]; push_cast; rw [sq_abs]; simp [tet]
  have q3 : (((c3 * H + X3.natAbs + 1).choose 3 + (c3 * H - X3.natAbs + 1).choose 3 : ℕ) : ℤ)
      = 2 * (tet (c3 * H) : ℤ) + (c3 * H : ℤ) * X3 ^ 2 := by
    rw [p3]; push_cast; rw [sq_abs]; simp [tet]
  set S := ((c1 * H + X1.natAbs + 1).choose 3 + (c1 * H - X1.natAbs + 1).choose 3
      + ((c2 * H + X2.natAbs + 1).choose 3 + (c2 * H - X2.natAbs + 1).choose 3)
      + ((c3 * H + X3.natAbs + 1).choose 3 + (c3 * H - X3.natAbs + 1).choose 3) : ℕ) with hS
  have key3 : 3 * (r : ℤ) = 3 * (S : ℤ) := by
    rw [hS]; push_cast at t1 t2 t3 q1 q2 q3 ⊢
    linear_combination hr - 3 * q1 - 3 * q2 - 3 * q3 - t1 - t2 - t3
  have key : r = S := by exact_mod_cast mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) key3
  have hsum : r = List.sum (List.map tet [c1 * H + X1.natAbs, c1 * H - X1.natAbs, c2 * H + X2.natAbs,
      c2 * H - X2.natAbs, c3 * H + X3.natAbs, c3 * H - X3.natAbs]) := by
    rw [key, hS]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tet]; ring
  rw [hsum]
  exact sumOfAtMost_tets 6 _ (by simp)

lemma zmod4_even : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
    (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide

lemma two_dvd_of_zmod4 (t : ℤ) (h : (t : ZMod 4) = 0 ∨ (t : ZMod 4) = 2) : 2 ∣ t := by
  rcases h with h | h
  · obtain ⟨c, hc⟩ := dvd_of_zmod t h; exact ⟨2 * c, by push_cast at hc; omega⟩
  · have h' : ((t - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; rfl
    obtain ⟨c, hc⟩ := dvd_of_zmod _ h'; exact ⟨2 * c + 1, by push_cast at hc; omega⟩

/-- Some pair of coordinates has `5 ∣ A² + B²` with `A ≡ ±2B`, when the sum of squares is `0, 1, 4 (mod 5)`. -/
lemma zmod5_pair : ∀ a b c : ZMod 5, (a ^ 2 + b ^ 2 + c ^ 2 = 0 ∨ a ^ 2 + b ^ 2 + c ^ 2 = 1 ∨
    a ^ 2 + b ^ 2 + c ^ 2 = 4) →
    ((2 * a + b = 0 ∧ a - 2 * b = 0) ∨ (2 * (-a) + b = 0 ∧ (-a) - 2 * b = 0)) ∨
    ((2 * a + c = 0 ∧ a - 2 * c = 0) ∨ (2 * (-a) + c = 0 ∧ (-a) - 2 * c = 0)) ∨
    ((2 * b + c = 0 ∧ b - 2 * c = 0) ∨ (2 * (-b) + c = 0 ∧ (-b) - 2 * c = 0)) := by decide

lemma two_sq_of_pair (A B : ℤ) (h1 : ((2 * A + B : ℤ) : ZMod 5) = 0) (h2 : ((A - 2 * B : ℤ) : ZMod 5) = 0) :
    ∃ u v : ℤ, A ^ 2 + B ^ 2 = 5 * (u ^ 2 + v ^ 2) := by
  obtain ⟨u, hu⟩ := dvd_of_zmod _ h1
  obtain ⟨v, hv⟩ := dvd_of_zmod _ h2
  refine ⟨u, v, ?_⟩
  push_cast at hu hv
  have : (25 : ℤ) * (A ^ 2 + B ^ 2) = 25 * (5 * (u ^ 2 + v ^ 2)) := by
    have e : (2 * A + B) ^ 2 + (A - 2 * B) ^ 2 = 5 * (A ^ 2 + B ^ 2) := by ring
    rw [hu, hv] at e; linear_combination -5 * e
  exact mul_left_cancel₀ (by norm_num) this

/-- **`4X² + 5Y² + 5Z²`.** -/
theorem rep_455 (m : ℕ) (h4 : 4 ∣ m) (h5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 4)
    (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) : ∃ X Y Z : ℤ, 4 * X ^ 2 + 5 * Y ^ 2 + 5 * Z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre m hne
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by exact_mod_cast h
  obtain ⟨w, hw⟩ := h4
  have m4 : ((a : ℤ) : ZMod 4) ^ 2 + ((b : ℤ) : ZMod 4) ^ 2 + ((c : ℤ) : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hz
    push_cast at this ⊢; rw [this, hw]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  obtain ⟨ea, eb, ec⟩ := zmod4_even _ _ _ m4
  have m5 : ((a : ℤ) : ZMod 5) ^ 2 + ((b : ℤ) : ZMod 5) ^ 2 + ((c : ℤ) : ZMod 5) ^ 2 = 0 ∨
      ((a : ℤ) : ZMod 5) ^ 2 + ((b : ℤ) : ZMod 5) ^ 2 + ((c : ℤ) : ZMod 5) ^ 2 = 1 ∨
      ((a : ℤ) : ZMod 5) ^ 2 + ((b : ℤ) : ZMod 5) ^ 2 + ((c : ℤ) : ZMod 5) ^ 2 = 4 := by
    have := congrArg (Int.cast : ℤ → ZMod 5) hz
    push_cast at this ⊢; rw [this]
    have hm : (m : ZMod 5) = ((m % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod m 5).symm
    rcases h5 with h | h | h <;> rw [hm, h] <;> simp
  -- generic finishing step: pair (A,B), remaining even coordinate C
  have fin : ∀ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = m → 2 ∣ C →
      ((((2 * A + B : ℤ) : ZMod 5) = 0 ∧ ((A - 2 * B : ℤ) : ZMod 5) = 0) ∨
       (((2 * (-A) + B : ℤ) : ZMod 5) = 0 ∧ (((-A) - 2 * B : ℤ) : ZMod 5) = 0)) →
      ∃ X Y Z : ℤ, 4 * X ^ 2 + 5 * Y ^ 2 + 5 * Z ^ 2 = m := by
    intro A B C hABC ⟨X, hX⟩ hp
    subst hX
    rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · obtain ⟨u, v, huv⟩ := two_sq_of_pair A B p1 p2
      exact ⟨X, u, v, by linear_combination hABC - huv⟩
    · obtain ⟨u, v, huv⟩ := two_sq_of_pair (-A) B p1 p2
      exact ⟨X, u, v, by linear_combination hABC - huv⟩
  rcases zmod5_pair _ _ _ m5 with hp | hp | hp
  · exact fin a b c hz (two_dvd_of_zmod4 _ ec) (by push_cast; exact hp)
  · exact fin a c b (by linear_combination hz) (two_dvd_of_zmod4 _ eb) (by push_cast; exact hp)
  · exact fin b c a (by linear_combination hz) (two_dvd_of_zmod4 _ ea) (by push_cast; exact hp)

lemma natAbs_le_of_sq' (X : ℤ) (B : ℕ) (h : X ^ 2 ≤ (B : ℤ) ^ 2) : X.natAbs ≤ B := by
  have h' : (X.natAbs : ℤ) ^ 2 ≤ (B : ℤ) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]; exact h
  have : X.natAbs ^ 2 ≤ B ^ 2 := by exact_mod_cast h'
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this

/-- **Rule (4,5,5).** Centres `4H, 5H, 5H`. -/
theorem six_rule_455 (H m r : ℕ) (hr : 3 * r + 14 * H = 314 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (h4 : 4 ∣ m) (h5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 4)
    (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := rep_455 m h4 h5 hne
  have hmz : (m : ℤ) ≤ 64 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 4 5 5 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 14 * H : ℤ) = 314 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

theorem six_rule_455_mod16 (H m r : ℕ) (hr : 3 * r + 14 * H = 314 * H ^ 3 + 3 * H * m)
    (hm : m ≤ 64 * H ^ 2) (h16 : m % 16 = 8) (h5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 4) :
    SumOfAtMost 3 6 r := by
  refine six_rule_455 H m r hr hm (by omega) h5 ?_
  intro e l he
  rcases e with _ | _ | e
  · simp at he; omega
  · simp at he; omega
  · have : 16 ∣ m := ⟨4 ^ e * (8 * l + 7), by rw [he, pow_succ, pow_succ]; ring⟩
    omega

/-- **`2X² + 2Y² + 5Z²`** for `m ≡ 7 (mod 8)`. -/
theorem rep_225 (m : ℕ) (h7 : m % 8 = 7) : ∃ X Y Z : ℤ, 2 * X ^ 2 + 2 * Y ^ 2 + 5 * Z ^ 2 = m := by
  obtain ⟨x, y, z, hG⟩ := G_rep m (notExc_of_mod8_G _ (by omega))
  have h8 : ((x : ZMod 8)) ^ 2 + (y : ZMod 8) ^ 2 + 5 * (z : ZMod 8) ^ 2 = 7 := by
    have := congrArg (Int.cast : ℤ → ZMod 8) hG
    push_cast at this; rw [this]
    have : (m : ZMod 8) = ((m % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod m 8).symm
    rw [this, h7]; rfl
  have hev : 2 ∣ x - y ∧ 2 ∣ x + y := by
    rcases zmod8_v12 _ _ _ h8 with hd | hs
    · obtain ⟨c, hc⟩ := four_dvd_of_zmod8 (x - y) (by push_cast; exact hd)
      exact ⟨⟨2 * c, by omega⟩, ⟨2 * c + y, by omega⟩⟩
    · obtain ⟨c, hc⟩ := four_dvd_of_zmod8 (x + y) (by push_cast; exact hs)
      exact ⟨⟨2 * c - y, by omega⟩, ⟨2 * c, by omega⟩⟩
  obtain ⟨⟨D, hD⟩, ⟨S, hS⟩⟩ := hev
  have hx : x = S + D := by omega
  have hy : y = S - D := by omega
  exact ⟨S, D, z, by rw [← hG, hx, hy]; ring⟩

/-- **Rule (2,2,5).** Centres `2H, 2H, 5H`. -/
theorem six_rule_225 (H m r : ℕ) (hr : 3 * r + 9 * H = 141 * H ^ 3 + 3 * H * m) (hm : m ≤ 8 * H ^ 2)
    (h7 : m % 8 = 7) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := rep_225 m h7
  have hmz : (m : ℤ) ≤ 8 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 2 2 5 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 9 * H : ℤ) = 141 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

/-- Regression: `n = 297205938224003816392771380627984632941902574991180367222906711216886803317`, `H = 255007790074960841539584`, `k = 12101851173433944134298282`. -/
theorem seven_regression_455 : SumOfAtMost 3 7 297205938224003816392771380627984632941902574991180367222906711216886803317 := by
  have hT : tet 12101851173433944134298282 = 295395702551356476534222914873244546859396906035129401620437579621302430581 := by
    have h := six_mul_tet_int 12101851173433944134298282
    have e : ((12101851173433944134298282 : ℕ) : ℤ) ^ 3 - (12101851173433944134298282 : ℕ) = 6 * 295395702551356476534222914873244546859396906035129401620437579621302430581 := by norm_num
    have : (tet 12101851173433944134298282 : ℤ) = 295395702551356476534222914873244546859396906035129401620437579621302430581 := by push_cast at h e; linarith
    exact_mod_cast this
  have h6 := six_rule_455_mod16 255007790074960841539584 292380719758657782610117756783766773510011254664 1810235672647339858548465754740086082505668956050965602469131595584372736 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := seven_of_six_add 1810235672647339858548465754740086082505668956050965602469131595584372736 12101851173433944134298282 h6
  rw [hT] at h7
  norm_num at h7 ⊢; exact h7

/-- Regression: `n = 283360964966030604636901030857107625627`, `H = 927712935936`, `k = 11375238242934`. -/
theorem seven_regression_225 : SumOfAtMost 3 7 283360964966030604636901030857107625627 := by
  have hT : tet 11375238242934 = 245318473419722402704682174864903165595 := by
    have h := six_mul_tet_int 11375238242934
    have e : ((11375238242934 : ℕ) : ℤ) ^ 3 - (11375238242934 : ℕ) = 6 * 245318473419722402704682174864903165595 := by norm_num
    have : (tet 11375238242934 : ℤ) = 245318473419722402704682174864903165595 := by push_cast at h e; linarith
    exact_mod_cast this
  have h6 := six_rule_225 927712935936 556138340673377076089303 38042491546308201932218855992204460032 (by norm_num) (by norm_num) (by norm_num)
  have h7 := seven_of_six_add 38042491546308201932218855992204460032 11375238242934 h6
  rw [hT] at h7
  norm_num at h7 ⊢; exact h7

end Tetrahedral

namespace Tetrahedral

open Simplex

lemma zmod4_one_odd : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 1 →
    ((b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2)) ∨ ((a = 0 ∨ a = 2) ∧ (c = 0 ∨ c = 2)) ∨
    ((a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)) := by decide

/-- **`x² + 4y² + 4z²`, class `0 mod 4`, with the small coordinate first**: `3x² ≤ m`. -/
theorem rep_144_zero (m : ℕ) (h4 : 4 ∣ m) (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 4 * y ^ 2 + 4 * z ^ 2 = m ∧ 3 * x ^ 2 ≤ m := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre m hne
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by exact_mod_cast h
  obtain ⟨w, hw⟩ := h4
  have m4 : ((a : ℤ) : ZMod 4) ^ 2 + ((b : ℤ) : ZMod 4) ^ 2 + ((c : ℤ) : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hz
    push_cast at this ⊢; rw [this, hw]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  obtain ⟨ea, eb, ec⟩ := zmod4_even _ _ _ m4
  obtain ⟨A, hA⟩ := two_dvd_of_zmod4 _ ea
  obtain ⟨B, hB⟩ := two_dvd_of_zmod4 _ eb
  obtain ⟨C, hC⟩ := two_dvd_of_zmod4 _ ec
  -- put the smallest coordinate first
  by_cases h1 : (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 ∧ (a : ℤ) ^ 2 ≤ (c : ℤ) ^ 2
  · exact ⟨a, B, C, by rw [← hz, hB, hC]; ring, by nlinarith [h1.1, h1.2]⟩
  · by_cases h2 : (b : ℤ) ^ 2 ≤ (c : ℤ) ^ 2
    · refine ⟨b, A, C, by rw [← hz, hA, hC]; ring, ?_⟩
      push_neg at h1
      by_cases h3 : (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2
      · have := h1 h3; nlinarith
      · nlinarith
    · refine ⟨c, A, B, by rw [← hz, hA, hB]; ring, ?_⟩
      push_neg at h1 h2
      by_cases h3 : (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2
      · have := h1 h3; nlinarith
      · nlinarith

/-- **`x² + 4y² + 4z²`, class `1 mod 4`** (the odd coordinate is `x`). -/
theorem rep_144_one (m : ℕ) (h1 : m % 4 = 1) (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 4 * y ^ 2 + 4 * z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre m hne
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by exact_mod_cast h
  have m4 : ((a : ℤ) : ZMod 4) ^ 2 + ((b : ℤ) : ZMod 4) ^ 2 + ((c : ℤ) : ZMod 4) ^ 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hz
    push_cast at this ⊢; rw [this]
    have : (m : ZMod 4) = ((m % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod m 4).symm
    rw [this, h1]; rfl
  rcases zmod4_one_odd _ _ _ m4 with ⟨eb, ec⟩ | ⟨ea, ec⟩ | ⟨ea, eb⟩
  · obtain ⟨B, hB⟩ := two_dvd_of_zmod4 _ eb; obtain ⟨C, hC⟩ := two_dvd_of_zmod4 _ ec
    exact ⟨a, B, C, by rw [← hz, hB, hC]; ring⟩
  · obtain ⟨A, hA⟩ := two_dvd_of_zmod4 _ ea; obtain ⟨C, hC⟩ := two_dvd_of_zmod4 _ ec
    exact ⟨b, A, C, by rw [← hz, hA, hC]; ring⟩
  · obtain ⟨A, hA⟩ := two_dvd_of_zmod4 _ ea; obtain ⟨B, hB⟩ := two_dvd_of_zmod4 _ eb
    exact ⟨c, A, B, by rw [← hz, hA, hB]; ring⟩

/-- **Rule (1,4,4) with the tripled cap.** Centres `H, 4H, 4H`; `3r + 9H = 129H³ + 3Hm`;
`4 ∣ m`, `m ≤ 3H²`, `m ≠ 4^e(8l+7)`. -/
theorem six_rule_144 (H m r : ℕ) (hr : 3 * r + 9 * H = 129 * H ^ 3 + 3 * H * m) (hm : m ≤ 3 * H ^ 2)
    (h4 : 4 ∣ m) (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ, hX⟩ := rep_144_zero m h4 hne
  have hmz : (m : ℤ) ≤ 3 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 1 4 4 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith)
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 9 * H : ℤ) = 129 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

end Tetrahedral

namespace Tetrahedral

open Simplex

lemma zmod4_G_even : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + 5 * z ^ 2 = 0 → (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) := by decide

/-- **`4X² + 4Y² + 5Z²`**: `4 ∣ m` and `5m ≠ 4^e(8l+7)`. -/
theorem rep_445 (m : ℕ) (h4 : 4 ∣ m) (hne : ∀ e l : ℕ, 5 * m ≠ 4 ^ e * (8 * l + 7)) :
    ∃ X Y Z : ℤ, 4 * X ^ 2 + 4 * Y ^ 2 + 5 * Z ^ 2 = m := by
  obtain ⟨x, y, z, hG⟩ := G_rep m hne
  obtain ⟨w, hw⟩ := h4
  have m4 : ((x : ZMod 4)) ^ 2 + (y : ZMod 4) ^ 2 + 5 * (z : ZMod 4) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hG
    push_cast at this; rw [this, hw]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  obtain ⟨ex, ey⟩ := zmod4_G_even _ _ _ m4
  obtain ⟨X, hX⟩ := two_dvd_of_zmod4 x ex
  obtain ⟨Y, hY⟩ := two_dvd_of_zmod4 y ey
  exact ⟨X, Y, z, by rw [← hG, hX, hY]; ring⟩

/-- **Rule (4,4,5).** Centres `4H, 4H, 5H`; `3r + 13H = 253H³ + 3Hm`; `4 ∣ m ≤ 64H²`, `5m ≠ 4^e(8l+7)`. -/
theorem six_rule_445 (H m r : ℕ) (hr : 3 * r + 13 * H = 253 * H ^ 3 + 3 * H * m) (hm : m ≤ 64 * H ^ 2)
    (h4 : 4 ∣ m) (hne : ∀ e l : ℕ, 5 * m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := rep_445 m h4 hne
  have hmz : (m : ℤ) ≤ 64 * (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 4 4 5 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 13 * H : ℤ) = 253 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

end Tetrahedral

namespace Tetrahedral

open Simplex

lemma zmod2_pair : ∀ a b c : ZMod 2, (a ^ 2 + b ^ 2 + c ^ 2 = 0 → (a = b ∧ c = 0) ∨ (a = c ∧ b = 0) ∨ (b = c ∧ a = 0)) := by
  decide

lemma zmod2_same : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide

lemma dvd2_of_zmod2 (t : ℤ) (h : (t : ZMod 2) = 0) : 2 ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).mp h

lemma half_sum (a b : ℤ) (h : ((a : ZMod 2)) = (b : ZMod 2)) : ∃ u v : ℤ, a = u + v ∧ b = u - v := by
  have : ((a - b : ℤ) : ZMod 2) = 0 := by push_cast; rw [h]; ring
  obtain ⟨k, hk⟩ := dvd2_of_zmod2 _ this
  exact ⟨b + k, k, by omega, by omega⟩

/-- **`x² + y² + 2z²`**: whenever `2m ≠ 4^e(8l+7)`. -/
theorem rep_112 (m : ℕ) (hne : ∀ e l : ℕ, 2 * m ≠ 4 ^ e * (8 * l + 7)) :
    ∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + 2 * Z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre (2 * m) hne
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 2 * m := by exact_mod_cast h
  have h2 : ((a : ℤ) : ZMod 2) ^ 2 + ((b : ℤ) : ZMod 2) ^ 2 + ((c : ℤ) : ZMod 2) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 2) hz
    push_cast at this ⊢; rw [this, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have fin : ∀ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 2 * m → (A : ZMod 2) = (B : ZMod 2) → (C : ZMod 2) = 0 →
      ∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + 2 * Z ^ 2 = m := by
    intro A B C hABC hAB hC
    obtain ⟨u, v, rfl, rfl⟩ := half_sum A B hAB
    obtain ⟨w, rfl⟩ := dvd2_of_zmod2 C hC
    exact ⟨u, v, w, by linarith [hABC]⟩
  rcases zmod2_pair _ _ _ h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact fin a b c hz e1 e2
  · exact fin a c b (by linarith) e1 e2
  · exact fin b c a (by linarith) e1 e2

/-- **`x² + 2y² + 2z²`**: whenever `m ≠ 4^e(8l+7)`. -/
theorem rep_122 (m : ℕ) (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre m hne
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = m := by exact_mod_cast h
  have fin : ∀ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = m → (B : ZMod 2) = (C : ZMod 2) →
      ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 2 * Z ^ 2 = m := by
    intro A B C hABC hBC
    obtain ⟨u, v, rfl, rfl⟩ := half_sum B C hBC
    exact ⟨A, u, v, by linarith [hABC]⟩
  rcases zmod2_same (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) with e | e | e
  · exact fin c a b (by linarith) (by exact_mod_cast e)
  · exact fin b a c (by linarith) (by exact_mod_cast e)
  · exact fin a b c hz (by exact_mod_cast e)

/-- **Rule (1,1,2).** Centres `H, H, 2H`; `3r + 4H = 10H³ + 3Hm`; `m ≤ H²`; `2m ≠ 4^e(8l+7)`. -/
theorem six_rule_112 (H m r : ℕ) (hr : 3 * r + 4 * H = 10 * H ^ 3 + 3 * H * m) (hm : m ≤ H ^ 2)
    (hne : ∀ e l : ℕ, 2 * m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := rep_112 m hne
  have hmz : (m : ℤ) ≤ (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 1 1 2 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 4 * H : ℤ) = 10 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

/-- **Rule (1,2,2).** Centres `H, 2H, 2H`; `3r + 5H = 17H³ + 3Hm`; `m ≤ H²`; `m ≠ 4^e(8l+7)`. -/
theorem six_rule_122 (H m r : ℕ) (hr : 3 * r + 5 * H = 17 * H ^ 3 + 3 * H * m) (hm : m ≤ H ^ 2)
    (hne : ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)) : SumOfAtMost 3 6 r := by
  obtain ⟨X, Y, Z, hXYZ⟩ := rep_122 m hne
  have hmz : (m : ℤ) ≤ (H : ℤ) ^ 2 := by exact_mod_cast hm
  refine six_of_centres r H 1 2 2 X Y Z ?_ ?_ ?_ ?_
  · exact natAbs_le_of_sq' X _ (by push_cast; nlinarith [sq_nonneg Y, sq_nonneg Z])
  · exact natAbs_le_of_sq' Y _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Z])
  · exact natAbs_le_of_sq' Z _ (by push_cast; nlinarith [sq_nonneg X, sq_nonneg Y])
  · have hrz : (3 * r + 5 * H : ℤ) = 17 * H ^ 3 + 3 * H * m := by exact_mod_cast hr
    push_cast; linear_combination hrz - 3 * (H : ℤ) * hXYZ

end Tetrahedral
