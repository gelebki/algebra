import Proofs.Form236
import Proofs.ThreeSquares.Legendre

/-!
# Unconditional seven-term certificates

With `ThreeSquares.legendre` the three-square hypothesis of every certificate is discharged by the
residue condition `NotExc m` (`m ≠ 4^e (8l+7)`). Each theorem below has hypotheses that are pure
arithmetic on `n, h, w, m` and concludes `SumOfAtMost 3 7 n`.

* `seven_A`    : centres `h,h,h`, `m ≤ h²`.
* `seven_B`    : centres `h,h,h`, `m % 3 ≠ 1`, `5m ≤ 6h²` (6/5 lemma).
* `seven_236`  : centres `2h,3h,6h`, `m % 3 ≠ 1`, `m ≤ 8h²`.
* `seven_112`  : centres `h,h,2h`, `m` even, `NotExc (2m)`, `2m ≤ 3h²` (lemma L112).
* `seven_122`  : centres `h,2h,2h`, `m % 4 ∈ {0,3}`, `m ≤ 3h²` (lemma L122, first branch).
-/

namespace Tetrahedral

open Simplex

/-- `m` is not of the form `4^e (8l + 7)`. -/
def NotExc (m : ℕ) : Prop := ∀ e l : ℕ, m ≠ 4 ^ e * (8 * l + 7)

lemma three_sq_int (m : ℕ) (hm : NotExc m) : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (m : ℤ) := by
  obtain ⟨a, b, c, h⟩ := ThreeSquares.legendre m hm
  exact ⟨a, b, c, by exact_mod_cast h⟩

theorem seven_A (n h w m : ℕ) (hm : NotExc m) (hb : m ≤ h ^ 2)
    (hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n := by
  obtain ⟨a, b, c, habc⟩ := three_sq_int m hm
  have hmZ : (m : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hb
  have ba : a.natAbs ≤ h := natAbs_le_of_sq a h (by nlinarith [sq_nonneg b, sq_nonneg c])
  have bb : b.natAbs ≤ h := natAbs_le_of_sq b h (by nlinarith [sq_nonneg a, sq_nonneg c])
  have bc : c.natAbs ≤ h := natAbs_le_of_sq c h (by nlinarith [sq_nonneg a, sq_nonneg b])
  refine seven_of_three_centres n h h h w a.natAbs b.natAbs c.natAbs ba bb bc ?_
  have hsq : h * a.natAbs ^ 2 + h * b.natAbs ^ 2 + h * c.natAbs ^ 2 = h * m := by
    have e : ((h * a.natAbs ^ 2 + h * b.natAbs ^ 2 + h * c.natAbs ^ 2 : ℕ) : ℤ)
        = ((h * m : ℕ) : ℤ) := by
      push_cast [Int.natCast_natAbs, sq_abs]; rw [← habc]; ring
    exact_mod_cast e
  rw [hn, ← hsq]; ring

theorem seven_B (n h w m : ℕ) (hm : NotExc m) (h3 : m % 3 ≠ 1) (hb : 5 * m ≤ 6 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n := by
  obtain ⟨a, b, c, habc⟩ := three_sq_int m hm
  exact seven_of_bounded_sq n h w m a b c habc h3 hb hn

theorem seven_236 (n h w m : ℕ) (hm : NotExc m) (h3 : m % 3 ≠ 1) (hb : m ≤ 8 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (2 * h + 1).choose 3 + 2 * (3 * h + 1).choose 3
      + 2 * (6 * h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n := by
  obtain ⟨a, b, c, habc⟩ := three_sq_int m hm
  exact seven_of_236 n h w m a b c habc h3 hb hn

lemma even_of_sum4 : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 → 2 * a = 0 := by decide

lemma two_dvd_of_sum4 (A B C : ℤ) (h : (4 : ℤ) ∣ A ^ 2 + B ^ 2 + C ^ 2) : (2 : ℤ) ∣ A := by
  have h0 : ((A ^ 2 + B ^ 2 + C ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have h2 := even_of_sum4 _ _ _ h0
  have : ((2 * A : ℤ) : ZMod 4) = 0 := by push_cast; exact h2
  have h4 : (4 : ℤ) ∣ 2 * A := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
  omega

/-- L112 core with `E` the largest coordinate. -/
lemma l112_core (m h : ℕ) (A B E : ℤ) (hm : A ^ 2 + B ^ 2 + E ^ 2 = 2 * (m : ℤ))
    (hev : m % 2 = 0) (hb : 2 * m ≤ 3 * h ^ 2) (hA : A ^ 2 ≤ E ^ 2) (hB : B ^ 2 ≤ E ^ 2) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2 ∧ y ^ 2 ≤ (h : ℤ) ^ 2
      ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  have h4 : (4 : ℤ) ∣ A ^ 2 + B ^ 2 + E ^ 2 := by
    rw [hm]; obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  obtain ⟨a, rfl⟩ := two_dvd_of_sum4 A B E h4
  have h4b : (4 : ℤ) ∣ B ^ 2 + (2 * a) ^ 2 + E ^ 2 := by
    have e : B ^ 2 + (2 * a) ^ 2 + E ^ 2 = (2 * a) ^ 2 + B ^ 2 + E ^ 2 := by ring
    rw [e]; exact h4
  obtain ⟨b, rfl⟩ := two_dvd_of_sum4 B (2 * a) E h4b
  have h4e : (4 : ℤ) ∣ E ^ 2 + (2 * a) ^ 2 + (2 * b) ^ 2 := by
    have e : E ^ 2 + (2 * a) ^ 2 + (2 * b) ^ 2 = (2 * a) ^ 2 + (2 * b) ^ 2 + E ^ 2 := by ring
    rw [e]; exact h4
  obtain ⟨e, rfl⟩ := two_dvd_of_sum4 E (2 * a) (2 * b) h4e
  have hbZ : 2 * (m : ℤ) ≤ 3 * (h : ℤ) ^ 2 := by exact_mod_cast hb
  refine ⟨a + b, a - b, e, by linarith, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (a - b)]
  · nlinarith [sq_nonneg (a + b)]
  · push_cast; nlinarith [sq_nonneg a, sq_nonneg b]

lemma l112 (m h : ℕ) (hm : NotExc (2 * m)) (hev : m % 2 = 0) (hb : 2 * m ≤ 3 * h ^ 2) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2 ∧ y ^ 2 ≤ (h : ℤ) ^ 2
      ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  obtain ⟨A, B, E, hABE⟩ := three_sq_int (2 * m) hm
  push_cast at hABE
  rcases le_total (A ^ 2) (E ^ 2) with h1 | h1 <;> rcases le_total (B ^ 2) (E ^ 2) with h2 | h2 <;>
    rcases le_total (A ^ 2) (B ^ 2) with h3 | h3
  all_goals first
    | exact l112_core m h A B E hABE hev hb h1 h2
    | exact l112_core m h A E B (by linarith) hev hb (by linarith) (by linarith)
    | exact l112_core m h B E A (by linarith) hev hb (by linarith) (by linarith)

theorem seven_112 (n h w m : ℕ) (hm : NotExc (2 * m)) (hev : m % 2 = 0) (hb : 2 * m ≤ 3 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 4 * (h + 1).choose 3 + 2 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz, bx, by', bz⟩ := l112 m h hm hev hb
  refine seven_of_three_centres n h h (2 * h) w x.natAbs y.natAbs z.natAbs
    (natAbs_le_of_sq x h bx) (natAbs_le_of_sq y h by') (natAbs_le_of_sq z (2 * h) bz) ?_
  have hsq : h * x.natAbs ^ 2 + h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 = h * m := by
    have e : ((h * x.natAbs ^ 2 + h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 : ℕ) : ℤ)
        = ((h * m : ℕ) : ℤ) := by
      push_cast [Int.natCast_natAbs, sq_abs]; rw [← hxyz]; ring
    exact_mod_cast e
  rw [hn, ← hsq]; ring

lemma sq_mod4_cases : ∀ a : ZMod 4, a ^ 2 = 0 ∨ a ^ 2 = 1 := by decide
lemma par_of_sum4 : ∀ a b c : ZMod 4, (a ^ 2 + b ^ 2 + c ^ 2 = 0 ∨ a ^ 2 + b ^ 2 + c ^ 2 = 3) →
    2 * (b - c) = 0 := by decide

/-- L122 core (`m ≡ 0, 3 (mod 4)`), `X` the smallest coordinate. -/
lemma l122_core (m h : ℕ) (X Y Z : ℤ) (hm : X ^ 2 + Y ^ 2 + Z ^ 2 = (m : ℤ))
    (h4 : m % 4 = 0 ∨ m % 4 = 3) (hb : m ≤ 3 * h ^ 2) (hY : X ^ 2 ≤ Y ^ 2) (hZ : X ^ 2 ≤ Z ^ 2) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2
      ∧ y ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  have hpar : (2 : ℤ) ∣ Y - Z := by
    have h0 : ((X ^ 2 + Y ^ 2 + Z ^ 2 : ℤ) : ZMod 4) = 0 ∨ ((X ^ 2 + Y ^ 2 + Z ^ 2 : ℤ) : ZMod 4) = 3 := by
      rw [hm]
      rcases h4 with h | h
      · left
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast Nat.dvd_of_mod_eq_zero h
      · right
        have : ((m : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
          rw [ZMod.intCast_eq_intCast_iff']; omega
        rw [this]; rfl
    push_cast at h0
    have h2 := par_of_sum4 _ _ _ h0
    have : ((2 * (Y - Z) : ℤ) : ZMod 4) = 0 := by push_cast; exact h2
    have h4' : (4 : ℤ) ∣ 2 * (Y - Z) := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
    omega
  obtain ⟨d, hd⟩ := hpar
  have hbZ : (m : ℤ) ≤ 3 * (h : ℤ) ^ 2 := by exact_mod_cast hb
  refine ⟨X, Z + d, d, ?_, ?_, ?_, ?_⟩
  · have hYv : Y = Z + 2 * d := by linarith
    rw [← hm, hYv]; ring
  · nlinarith
  · have hYv : Y = Z + 2 * d := by linarith
    have e1 : 2 * (Z + d) ^ 2 ≤ Y ^ 2 + Z ^ 2 := by rw [hYv]; nlinarith [sq_nonneg d]
    push_cast
    nlinarith [sq_nonneg X, sq_nonneg (h : ℤ)]
  · have hYv : Y = Z + 2 * d := by linarith
    have e1 : 2 * d ^ 2 ≤ Y ^ 2 + Z ^ 2 := by rw [hYv]; nlinarith [sq_nonneg (Z + d)]
    push_cast
    nlinarith [sq_nonneg X, sq_nonneg (h : ℤ)]

lemma l122a (m h : ℕ) (hm : NotExc m) (h4 : m % 4 = 0 ∨ m % 4 = 3) (hb : m ≤ 3 * h ^ 2) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2
      ∧ y ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  obtain ⟨A, B, C, hABC⟩ := three_sq_int m hm
  rcases le_total (A ^ 2) (B ^ 2) with h1 | h1 <;> rcases le_total (A ^ 2) (C ^ 2) with h2 | h2 <;>
    rcases le_total (B ^ 2) (C ^ 2) with h3 | h3
  all_goals first
    | exact l122_core m h A B C hABC h4 hb h1 h2
    | exact l122_core m h B A C (by linarith) h4 hb (by linarith) (by linarith)
    | exact l122_core m h C A B (by linarith) h4 hb (by linarith) (by linarith)

theorem seven_122 (n h w m : ℕ) (hm : NotExc m) (h4 : m % 4 = 0 ∨ m % 4 = 3)
    (hb : m ≤ 3 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (h + 1).choose 3 + 4 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz, bx, by', bz⟩ := l122a m h hm h4 hb
  refine seven_of_three_centres n h (2 * h) (2 * h) w x.natAbs y.natAbs z.natAbs
    (natAbs_le_of_sq x h bx) (natAbs_le_of_sq y (2 * h) by') (natAbs_le_of_sq z (2 * h) bz) ?_
  have hsq : h * x.natAbs ^ 2 + 2 * h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 = h * m := by
    have e : ((h * x.natAbs ^ 2 + 2 * h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 : ℕ) : ℤ)
        = ((h * m : ℕ) : ℤ) := by
      push_cast [Int.natCast_natAbs, sq_abs]; rw [← hxyz]; ring
    exact_mod_cast e
  rw [hn, ← hsq]; ring

/-! ### Small-size adapters (`m ≤ h²`) for the forms (1,1,2) and (1,2,2) -/

lemma par_two : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 ∨ a ^ 2 + b ^ 2 + c ^ 2 = 2 →
    (2 * (a - b) = 0 ∧ 2 * c = 0) ∨ (2 * (a - c) = 0 ∧ 2 * b = 0) ∨ (2 * (b - c) = 0 ∧ 2 * a = 0) := by
  decide

lemma two_dvd_of_z4 (A : ℤ) (h : ((2 * A : ℤ) : ZMod 4) = 0) : (2 : ℤ) ∣ A := by
  have h4 : (4 : ℤ) ∣ 2 * A := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h
  omega

/-- Core of the (1,1,2) small adapter: `A ≡ B (mod 2)`, `E` even. -/
lemma s112_core (m h : ℕ) (A B E : ℤ) (hm : A ^ 2 + B ^ 2 + E ^ 2 = 2 * (m : ℤ))
    (hb : m ≤ h ^ 2) (hAB : (2 : ℤ) ∣ A - B) (hE : (2 : ℤ) ∣ E) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2 ∧ y ^ 2 ≤ (h : ℤ) ^ 2
      ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  obtain ⟨d, hd⟩ := hAB
  obtain ⟨e, rfl⟩ := hE
  have hA : A = B + 2 * d := by linarith
  subst hA
  have hbZ : (m : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hb
  have id : 2 * (B + d) ^ 2 + 2 * d ^ 2 + 4 * e ^ 2 = 2 * (m : ℤ) := by linear_combination hm
  have q1 := sq_nonneg (B + d)
  have q2 := sq_nonneg d
  have q3 := sq_nonneg e
  refine ⟨B + d, d, e, by linarith, by linarith, by linarith, ?_⟩
  have e2 : (((2 * h : ℕ) : ℤ)) ^ 2 = 4 * (h : ℤ) ^ 2 := by push_cast; ring
  rw [e2]; linarith [sq_nonneg (h : ℤ)]

lemma s112 (m h : ℕ) (hm : NotExc (2 * m)) (hb : m ≤ h ^ 2) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2 ∧ y ^ 2 ≤ (h : ℤ) ^ 2
      ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  obtain ⟨A, B, E, hABE⟩ := three_sq_int (2 * m) hm
  push_cast at hABE
  have h0 : ((A ^ 2 + B ^ 2 + E ^ 2 : ℤ) : ZMod 4) = 0 ∨ ((A ^ 2 + B ^ 2 + E ^ 2 : ℤ) : ZMod 4) = 2 := by
    rw [hABE]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨k, by rw [hk]; push_cast; ring⟩
    · right
      have : ((2 * (m : ℤ) : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
        rw [ZMod.intCast_eq_intCast_iff']; rw [hk]; push_cast; omega
      rw [this]; rfl
  push_cast at h0
  rcases par_two _ _ _ h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact s112_core m h A B E hABE hb (two_dvd_of_z4 _ (by push_cast; exact h1))
      (two_dvd_of_z4 _ (by push_cast; exact h2))
  · exact s112_core m h A E B (by linarith) hb (two_dvd_of_z4 _ (by push_cast; exact h1))
      (two_dvd_of_z4 _ (by push_cast; exact h2))
  · exact s112_core m h B E A (by linarith) hb (two_dvd_of_z4 _ (by push_cast; exact h1))
      (two_dvd_of_z4 _ (by push_cast; exact h2))

/-- **(1,1,2), small size:** centres `h,h,2h`, `m ≤ h²`, `NotExc (2m)` (any parity of `m`). -/
theorem seven_112_small (n h w m : ℕ) (hm : NotExc (2 * m)) (hb : m ≤ h ^ 2)
    (hn : n = (w + 1).choose 3 + 4 * (h + 1).choose 3 + 2 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz, bx, by', bz⟩ := s112 m h hm hb
  refine seven_of_three_centres n h h (2 * h) w x.natAbs y.natAbs z.natAbs
    (natAbs_le_of_sq x h bx) (natAbs_le_of_sq y h by') (natAbs_le_of_sq z (2 * h) bz) ?_
  have hsq : h * x.natAbs ^ 2 + h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 = h * m := by
    have e : ((h * x.natAbs ^ 2 + h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 : ℕ) : ℤ)
        = ((h * m : ℕ) : ℤ) := by
      push_cast [Int.natCast_natAbs, sq_abs]; rw [← hxyz]; ring
    exact_mod_cast e
  rw [hn, ← hsq]; ring

lemma par_any : ∀ a b c : ZMod 2, a = b ∨ a = c ∨ b = c := by decide

lemma two_dvd_sub_of_z2 (A B : ℤ) (h : (A : ZMod 2) = B) : (2 : ℤ) ∣ A - B := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub A B 2).mp h
  rw [dvd_sub_comm] at this
  exact_mod_cast this

/-- Core of the (1,2,2) small adapter: `B ≡ C (mod 2)`. -/
lemma s122_core (m h : ℕ) (A B C : ℤ) (hm : A ^ 2 + B ^ 2 + C ^ 2 = (m : ℤ))
    (hb : m ≤ h ^ 2) (hBC : (2 : ℤ) ∣ B - C) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2
      ∧ y ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  obtain ⟨d, hd⟩ := hBC
  have hB : B = C + 2 * d := by linarith
  subst hB
  have hbZ : (m : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hb
  have id : A ^ 2 + 2 * (C + d) ^ 2 + 2 * d ^ 2 = (m : ℤ) := by linear_combination hm
  have q1 := sq_nonneg (C + d)
  have q2 := sq_nonneg d
  have q3 := sq_nonneg A
  have e2 : (((2 * h : ℕ) : ℤ)) ^ 2 = 4 * (h : ℤ) ^ 2 := by push_cast; ring
  have q4 := sq_nonneg (h : ℤ)
  refine ⟨A, C + d, d, by linarith, by linarith, by rw [e2]; linarith, by rw [e2]; linarith⟩

lemma s122 (m h : ℕ) (hm : NotExc m) (hb : m ≤ h ^ 2) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = m ∧ x ^ 2 ≤ (h : ℤ) ^ 2
      ∧ y ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 ∧ z ^ 2 ≤ ((2 * h : ℕ) : ℤ) ^ 2 := by
  obtain ⟨A, B, C, hABC⟩ := three_sq_int m hm
  rcases par_any (A : ZMod 2) B C with h1 | h1 | h1
  · exact s122_core m h C A B (by linarith) hb (two_dvd_sub_of_z2 _ _ h1)
  · exact s122_core m h B A C (by linarith) hb (two_dvd_sub_of_z2 _ _ h1)
  · exact s122_core m h A B C hABC hb (two_dvd_sub_of_z2 _ _ h1)

/-- **(1,2,2), small size:** centres `h,2h,2h`, `m ≤ h²`, `NotExc m`. -/
theorem seven_122_small (n h w m : ℕ) (hm : NotExc m) (hb : m ≤ h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (h + 1).choose 3 + 4 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz, bx, by', bz⟩ := s122 m h hm hb
  refine seven_of_three_centres n h (2 * h) (2 * h) w x.natAbs y.natAbs z.natAbs
    (natAbs_le_of_sq x h bx) (natAbs_le_of_sq y (2 * h) by') (natAbs_le_of_sq z (2 * h) bz) ?_
  have hsq : h * x.natAbs ^ 2 + 2 * h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 = h * m := by
    have e : ((h * x.natAbs ^ 2 + 2 * h * y.natAbs ^ 2 + 2 * h * z.natAbs ^ 2 : ℕ) : ℤ)
        = ((h * m : ℕ) : ℤ) := by
      push_cast [Int.natCast_natAbs, sq_abs]; rw [← hxyz]; ring
    exact_mod_cast e
  rw [hn, ← hsq]; ring

end Tetrahedral

#print axioms Tetrahedral.seven_A
#print axioms Tetrahedral.seven_B
#print axioms Tetrahedral.seven_236
#print axioms Tetrahedral.seven_112
#print axioms Tetrahedral.seven_122
#print axioms Tetrahedral.seven_112_small
#print axioms Tetrahedral.seven_122_small
