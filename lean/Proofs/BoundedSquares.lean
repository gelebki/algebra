import Proofs.Stagger
import Proofs.ThreeSquares.Main
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounded three-square representations (the 6/5 lemma)

If `m = a² + b² + c²`, `m % 3 ≠ 1` and `5m ≤ 6h²`, then `m` has a three-square representation with
all coordinates in `[-h, h]`.

Proof: flip signs of `b, c` so that `a − b − c ≡ 0 (mod 3)`; then `U = A/3` with
`A = [[1,2,2],[2,1,-2],[-2,2,-1]]` (`AAᵀ = 9I`) maps `(a,b,c)` to an integer vector of the same norm.
If both vectors had a coordinate exceeding `h`, Cauchy–Schwarz with `‖3eᵢ ± Aⱼ‖² ≤ 30` would give
`36h² < (3|vᵢ| + 3|uⱼ|)² ≤ 30m ≤ 36h²`.

Corollary `seven_of_bounded_sq`: `n = Q(w) + 6Q(h) + h·m` with such an `m` is a sum of ≤ 7 tetrahedral
numbers. Unconditional instance for `m ≡ 3 (mod 8)` via the repository's three-square theorem; for
general `m` the hypothesis "`m` is a sum of three squares" is Legendre's theorem (paper dependency).
-/

namespace Tetrahedral

open Simplex

lemma cs3 (x1 x2 x3 y1 y2 y3 : ℤ) :
    (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x1 * y3 - x3 * y1),
    sq_nonneg (x2 * y3 - x3 * y2)]

lemma cs_bound (L1 L2 L3 a b c m : ℤ) (hm : a ^ 2 + b ^ 2 + c ^ 2 = m)
    (hL : L1 ^ 2 + L2 ^ 2 + L3 ^ 2 ≤ 30) : (L1 * a + L2 * b + L3 * c) ^ 2 ≤ 30 * m := by
  have h1 := cs3 L1 L2 L3 a b c
  have h0 : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  rw [hm] at h1 h0
  nlinarith

lemma pair_contra (p q m h : ℤ) (hp : h < |p|) (hq : h < |q|)
    (h1 : (3 * p + 3 * q) ^ 2 ≤ 30 * m) (h2 : (3 * p - 3 * q) ^ 2 ≤ 30 * m)
    (hb : 5 * m ≤ 6 * h ^ 2) (h0 : 0 ≤ h) : False := by
  rcases le_or_gt 0 p with hp0 | hp0 <;> rcases le_or_gt 0 q with hq0 | hq0
  · rw [abs_of_nonneg hp0] at hp; rw [abs_of_nonneg hq0] at hq; nlinarith
  · rw [abs_of_nonneg hp0] at hp; rw [abs_of_neg hq0] at hq; nlinarith
  · rw [abs_of_neg hp0] at hp; rw [abs_of_nonneg hq0] at hq; nlinarith
  · rw [abs_of_neg hp0] at hp; rw [abs_of_neg hq0] at hq; nlinarith

lemma sign_fix : ∀ a b c : ZMod 3, a ^ 2 + b ^ 2 + c ^ 2 ≠ 1 →
    ∃ s t : ZMod 3, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ a - s * b - t * c = 0 := by
  decide

/-- **6/5 lemma.** -/
theorem bounded_three_sq (m h : ℤ) (a b c : ℤ) (hm : a ^ 2 + b ^ 2 + c ^ 2 = m) (h3 : m % 3 ≠ 1)
    (hb : 5 * m ≤ 6 * h ^ 2) (h0 : 0 ≤ h) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m ∧ |x| ≤ h ∧ |y| ≤ h ∧ |z| ≤ h := by
  -- choose signs
  have hz : ((a : ZMod 3)) ^ 2 + (b : ZMod 3) ^ 2 + (c : ZMod 3) ^ 2 ≠ 1 := by
    intro hcon
    have : ((m : ℤ) : ZMod 3) = 1 := by rw [← hm]; push_cast; exact hcon
    have h' : ((m - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [this]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    omega
  obtain ⟨s, t, hs, ht, hst⟩ := sign_fix _ _ _ hz
  -- lift signs to integers
  obtain ⟨S, hS1, hS⟩ : ∃ S : ℤ, (S = 1 ∨ S = -1) ∧ ((S : ZMod 3) = s) := by
    rcases hs with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℤ, (T = 1 ∨ T = -1) ∧ ((T : ZMod 3) = t) := by
    rcases ht with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  have hbsq : (S * b) ^ 2 = b ^ 2 := by rcases hS1 with h | h <;> simp [h]
  have hcsq : (T * c) ^ 2 = c ^ 2 := by rcases hT1 with h | h <;> simp [h]
  have hdiv : (3 : ℤ) ∣ a - S * b - T * c := by
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - S * b - T * c) 3).mp
      (by push_cast; rw [hS, hT]; exact hst)
    exact_mod_cast h'
  obtain ⟨k, hk⟩ := hdiv
  have ha : a = S * b + T * c + 3 * k := by linarith
  set b' := S * b with hb'
  set c' := T * c with hc'
  set x1 := k + b' + c' with hx1
  set x2 := b' + 2 * k with hx2
  set x3 := -c' - 2 * k with hx3
  have e1 : 3 * x1 = a + 2 * b' + 2 * c' := by rw [ha]; ring
  have e2 : 3 * x2 = 2 * a + b' - 2 * c' := by rw [ha]; ring
  have e3 : 3 * x3 = -2 * a + 2 * b' - c' := by rw [ha]; ring
  have hm' : a ^ 2 + b' ^ 2 + c' ^ 2 = m := by rw [hbsq, hcsq]; exact hm
  have hnorm : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = m := by rw [← hm', ha]; ring
  by_cases hv : |a| ≤ h ∧ |b'| ≤ h ∧ |c'| ≤ h
  · exact ⟨a, b', c', hm', hv.1, hv.2.1, hv.2.2⟩
  by_cases hu : |x1| ≤ h ∧ |x2| ≤ h ∧ |x3| ≤ h
  · exact ⟨x1, x2, x3, hnorm, hu.1, hu.2.1, hu.2.2⟩
  exfalso
  have hv' : h < |a| ∨ h < |b'| ∨ h < |c'| := by
    by_contra hh; push_neg at hh; exact hv ⟨hh.1, hh.2.1, hh.2.2⟩
  have hu' : h < |x1| ∨ h < |x2| ∨ h < |x3| := by
    by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2.1, hh.2.2⟩
  -- 3·x_j as linear forms in (a,b',c')
  have M : 30 * m ≤ 36 * h ^ 2 := by linarith
  rcases hv' with hi | hi | hi <;> rcases hu' with hj | hj | hj
  · exact pair_contra a x1 m h hi hj
      (by have e : 3 * a + 3 * x1 = (4) * a + (2) * b' + (2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * a - 3 * x1 = (2) * a + (-2) * b' + (-2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra a x2 m h hi hj
      (by have e : 3 * a + 3 * x2 = (5) * a + (1) * b' + (-2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * a - 3 * x2 = (1) * a + (-1) * b' + (2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra a x3 m h hi hj
      (by have e : 3 * a + 3 * x3 = (1) * a + (2) * b' + (-1) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * a - 3 * x3 = (5) * a + (-2) * b' + (1) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra b' x1 m h hi hj
      (by have e : 3 * b' + 3 * x1 = (1) * a + (5) * b' + (2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * b' - 3 * x1 = (-1) * a + (1) * b' + (-2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra b' x2 m h hi hj
      (by have e : 3 * b' + 3 * x2 = (2) * a + (4) * b' + (-2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * b' - 3 * x2 = (-2) * a + (2) * b' + (2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra b' x3 m h hi hj
      (by have e : 3 * b' + 3 * x3 = (-2) * a + (5) * b' + (-1) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * b' - 3 * x3 = (2) * a + (1) * b' + (1) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra c' x1 m h hi hj
      (by have e : 3 * c' + 3 * x1 = (1) * a + (2) * b' + (5) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * c' - 3 * x1 = (-1) * a + (-2) * b' + (1) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra c' x2 m h hi hj
      (by have e : 3 * c' + 3 * x2 = (2) * a + (1) * b' + (1) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * c' - 3 * x2 = (-2) * a + (-1) * b' + (5) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0
  · exact pair_contra c' x3 m h hi hj
      (by have e : 3 * c' + 3 * x3 = (-2) * a + (2) * b' + (2) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num))
      (by have e : 3 * c' - 3 * x3 = (2) * a + (-2) * b' + (4) * c' := (by linarith); rw [e]; exact cs_bound _ _ _ a b' c' m hm' (by norm_num)) hb h0

/-- **Seven-term corollary** (equal centres `h`): if `n = Q(w) + 6Q(h) + h·m` where `m` is a sum of
three squares, `m % 3 ≠ 1` and `5m ≤ 6h²`, then `n` is a sum of at most seven tetrahedral numbers. -/
theorem seven_of_bounded_sq (n h w m : ℕ) (a b c : ℤ) (hm : a ^ 2 + b ^ 2 + c ^ 2 = (m : ℤ))
    (h3 : m % 3 ≠ 1) (hb : 5 * m ≤ 6 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n := by
  obtain ⟨x, y, z, hxyz, hx, hy, hz⟩ :=
    bounded_three_sq (m : ℤ) (h : ℤ) a b c hm (by omega) (by exact_mod_cast hb) (by positivity)
  refine seven_of_three_centres n h h h w x.natAbs y.natAbs z.natAbs
    (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact abs_le.mpr (abs_le.mp hx))
    (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact abs_le.mpr (abs_le.mp hy))
    (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact abs_le.mpr (abs_le.mp hz)) ?_
  have hsq : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    push_cast [Int.natCast_natAbs, sq_abs]; exact hxyz
  have hsq' : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = m := by exact_mod_cast hsq
  rw [hn, ← hsq']; ring

/-- Unconditional instance (no Legendre needed): `m ≡ 3 (mod 8)`, `m % 3 ≠ 1`. -/
theorem seven_of_bounded_sq_mod8 (n h w m : ℕ) (h8 : m % 8 = 3) (h3 : m % 3 ≠ 1)
    (hb : 5 * m ≤ 6 * h ^ 2) (hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  obtain ⟨a, b, c, habc⟩ := ThreeSquares.three_sq_of_mod_eight m h8
  exact seven_of_bounded_sq n h w m a b c (by exact_mod_cast habc) h3 hb hn

end Tetrahedral

#print axioms Tetrahedral.bounded_three_sq
#print axioms Tetrahedral.seven_of_bounded_sq
#print axioms Tetrahedral.seven_of_bounded_sq_mod8
