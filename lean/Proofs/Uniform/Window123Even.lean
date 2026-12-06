import Proofs.Uniform.Window123

/-!
# The even branch of the `(1,2,3)` window, widened to `[12H³, 16H³]`

Write `H = 2^h`, `2H ∣ r`, `r = Hs`, and `m = s + 2 − 12H²`. Then `m` is even and `0 ≤ m ≤ 4H²`.

* If `NotExc(6m)`, `rep_123` gives `m = x² + 2y² + 3z²`. Since `m` is even, `x ≡ z (mod 2)`.
  `even_control` rotates `(x, z)`, preserving `x² + 3z²`, so that `4x'² ≤ x'² + 3z'² ≤ m ≤ 4H²`:
  if `|x| > |z|`, take `x' = (X − 3Z)/2` and `z' = (X + Z)/2`. Then `|x'| ≤ H`, `|y| ≤ 2H`,
  `|z'| ≤ 3H`, and the centres are `(H, 2H, 3H)`.
* Otherwise `m = 2x` with `x ≤ 2H²`, and `3x = 4^e·(8l+7)`, so `x = 4^e·w` with `w ≡ 5 (mod 8)`.
  Since `w ≥ 5`, `4^e ≤ 2H²/5 < H²` and `e < h`. So `x + 2H²` has odd part `≡ 5 (mod 8)`, and
  it is at most `4H²`. Use equal centres at `2H` (`six_of_divisor`).
-/

namespace Tetrahedral

open Simplex

/-- **Coordinate control.** For `x ≡ z (mod 2)` there are `x', z'` with
`x'² + 3z'² = x² + 3z²` and `4x'² ≤ x'² + 3z'²` (i.e. `x'² ≤ z'²`). -/
lemma even_control (x z : ℤ) (hp : 2 ∣ x - z) :
    ∃ x' z' : ℤ, x' ^ 2 + 3 * z' ^ 2 = x ^ 2 + 3 * z ^ 2 ∧ x' ^ 2 ≤ z' ^ 2 := by
  by_cases hxz : x ^ 2 ≤ z ^ 2
  · exact ⟨x, z, rfl, hxz⟩
  · push_neg at hxz
    set X := |x|; set Z := |z|
    have hX : X ^ 2 = x ^ 2 := sq_abs x
    have hZ : Z ^ 2 = z ^ 2 := sq_abs z
    have hX0 : 0 ≤ X := abs_nonneg x
    have hZ0 : 0 ≤ Z := abs_nonneg z
    have hZX : Z < X := by
      by_contra hc; push_neg at hc
      have : X ^ 2 ≤ Z ^ 2 := by nlinarith
      linarith
    have hpar : 2 ∣ X - Z := by
      have h1 : 2 ∣ X - x := by
        rcases abs_choice x with h | h <;> rw [show X = |x| from rfl, h]
        · simp
        · exact ⟨-x, by ring⟩
      have h2 : 2 ∣ Z - z := by
        rcases abs_choice z with h | h <;> rw [show Z = |z| from rfl, h]
        · simp
        · exact ⟨-z, by ring⟩
      have : X - Z = (X - x) - (Z - z) + (x - z) := by ring
      rw [this]; exact dvd_add (dvd_sub h1 h2) hp
    obtain ⟨c, hc⟩ := hpar
    -- x' = (X − 3Z)/2 = c − Z, z' = (X + Z)/2 = c + Z
    refine ⟨c - Z, c + Z, ?_, ?_⟩
    · have hXc : X = 2 * c + Z := by linarith
      rw [← hX, ← hZ, hXc]; ring
    · have hXc : X = 2 * c + Z := by linarith
      have hc0 : 0 < c := by linarith
      nlinarith

/-- The 2-adic step with the wider bound `x ≤ 2^(2h+1)`, using `w ≥ 5`. -/
lemma notExc_shift_wide (h x : ℕ) (hx : x ≤ 2 ^ (2 * h + 1)) (hexc : ¬ NotExc (3 * x)) :
    NotExc (x + 2 ^ (2 * h + 1)) := by
  unfold NotExc at hexc; push_neg at hexc
  obtain ⟨e, l, he⟩ := hexc
  have h4 : 4 ^ e ∣ x := by
    have : 4 ^ e ∣ 3 * x := ⟨_, he⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_left e (by norm_num : Nat.Coprime 4 3)) this)
  obtain ⟨w, hw⟩ := h4
  have hw3 : 3 * w = 8 * l + 7 := by
    have hpos : 0 < 4 ^ e := by positivity
    have : 4 ^ e * (3 * w) = 4 ^ e * (8 * l + 7) := by rw [← he, hw]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hw5 : 5 ≤ w := by omega
  have he' : e < h := by
    by_contra hc; push_neg at hc
    have h1 : 2 ^ (2 * h) ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
    have h2 : 5 * 2 ^ (2 * e) ≤ x := by rw [hw, ← e4]; nlinarith
    have hg : 0 < 2 ^ (2 * e) := by positivity
    have h3 : 2 ^ (2 * h + 1) = 2 * 2 ^ (2 * h) := by rw [pow_succ]; ring
    omega
  have hsplit : x + 2 ^ (2 * h + 1) = 4 ^ e * (w + 8 * 2 ^ (2 * h - 2 - 2 * e)) := by
    rw [hw, mul_add]; congr 1
    rw [show (4 : ℕ) ^ e = 2 ^ (2 * e) by rw [pow_mul]; norm_num, show (8 : ℕ) = 2 ^ 3 by norm_num,
      ← pow_add, ← pow_add]
    congr 1; omega
  rw [hsplit]
  exact notExc_pow4_mul e _ (by omega)

/-- **Widened even window (unconditional).** `H = 2^h`, `2H ∣ r`, `12H³ ≤ r + 2H ≤ 16H³`. -/
theorem six_window_even (h r : ℕ) (hdiv : 2 * 2 ^ h ∣ r)
    (hlo : 12 * (2 ^ h) ^ 3 ≤ r + 2 * 2 ^ h) (hhi : r + 2 * 2 ^ h ≤ 16 * (2 ^ h) ^ 3) :
    SumOfAtMost 3 6 r := by
  set H := 2 ^ h with hH
  have hH0 : 0 < H := by positivity
  obtain ⟨t, rfl⟩ := hdiv
  set s := 2 * t with hs
  have hrs : 2 * H * t = H * s := by rw [hs]; ring
  rw [hrs] at hlo hhi ⊢
  have hs1 : 12 * H ^ 2 ≤ s + 2 := by
    have : H * (12 * H ^ 2) ≤ H * (s + 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hH0
  have hs2 : s + 2 ≤ 16 * H ^ 2 := by
    have : H * (s + 2) ≤ H * (16 * H ^ 2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hH0
  set m := s + 2 - 12 * H ^ 2 with hm
  have hmH : m ≤ 4 * H ^ 2 := by omega
  have hmeven : m % 2 = 0 := by omega
  have hrm : (H * s : ℤ) = 12 * (H : ℤ) ^ 3 - 2 * H + H * m := by
    have : (m : ℤ) = s + 2 - 12 * H ^ 2 := by rw [hm]; push_cast [hs1]; ring
    rw [this]; ring
  by_cases h6 : NotExc (6 * m)
  · obtain ⟨x, y, z, hxyz⟩ := rep_123 m h6
    have hpar : 2 ∣ x - z := by
      have hm2 : (m : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; omega
      have hz2 : (x : ZMod 2) ^ 2 + 2 * (y : ZMod 2) ^ 2 + 3 * (z : ZMod 2) ^ 2 = 0 := by
        have := congrArg (fun t : ℤ => (t : ZMod 2)) hxyz
        push_cast at this; rw [this, hm2]
      have key : ∀ a b c : ZMod 2, a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = 0 → a = c := by decide
      have := key _ _ _ hz2
      have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub z x 2).mp this.symm
      exact_mod_cast h'
    obtain ⟨x', z', hq, hle⟩ := even_control x z hpar
    have hmz : (m : ℤ) ≤ 4 * (H : ℤ) ^ 2 := by exact_mod_cast hmH
    have hx2 := sq_nonneg x'; have hy2 := sq_nonneg y; have hz2 := sq_nonneg z'
    have hsum : x' ^ 2 + 2 * y ^ 2 + 3 * z' ^ 2 = m := by linarith
    have bx : x'.natAbs ≤ 1 * H := by
      have : x' ^ 2 ≤ ((1 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
    have by' : y.natAbs ≤ 2 * H := by
      have : y ^ 2 ≤ ((2 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
    have bz : z'.natAbs ≤ 3 * H := by
      have : z' ^ 2 ≤ ((3 * H : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
      have := Int.natAbs_le_iff_sq_le.mpr (by simpa using this); simpa [Int.natAbs_mul] using this
    refine six_of_centres (H * s) H 1 2 3 x' y z' bx by' bz ?_
    push_cast; rw [hrm, ← hsum]; ring
  · obtain ⟨x, hx⟩ : ∃ x, m = 2 * x := ⟨m / 2, by omega⟩
    have hx3 : ¬ NotExc (3 * x) := by
      intro hn; apply h6
      rw [hx, show 6 * (2 * x) = 4 ^ 1 * (3 * x) by ring]
      intro f l hf
      rcases f with _ | f
      · simp at hf; omega
      · apply hn f l
        have : 4 * (3 * x) = 4 * (4 ^ f * (8 * l + 7)) := by
          have e1 : 4 ^ 1 * (3 * x) = 4 * (3 * x) := by ring
          rw [← e1, hf, pow_succ]; ring
        omega
    have hH2 : H ^ 2 = 2 ^ (2 * h) := by rw [hH, ← pow_mul, mul_comm]
    have hP : 2 ^ (2 * h + 1) = 2 * H ^ 2 := by rw [hH2, pow_succ]; ring
    have hxle : x ≤ 2 ^ (2 * h + 1) := by rw [hP]; omega
    have hM := notExc_shift_wide h x hxle hx3
    rw [hP] at hM
    refine six_of_divisor (H * s) (2 * H) (x + 2 * H ^ 2) (by nlinarith) hM ?_
    have h6t := six_mul_tet_int (2 * H)
    have : ((H * s : ℕ) : ℤ) = 6 * (tet (2 * H) : ℤ) + (2 * H : ℤ) * ((x : ℤ) + 2 * H ^ 2) := by
      push_cast at h6t ⊢
      rw [h6t]
      have : (m : ℤ) = 2 * x := by exact_mod_cast hx
      linear_combination hrm + (H : ℤ) * this
    exact_mod_cast this

end Tetrahedral
