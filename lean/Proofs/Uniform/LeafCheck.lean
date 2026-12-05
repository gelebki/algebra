import Mathlib

/-!
# Computational leaf checks (mirror of `research/sevens/cover/replay.py`)

Pure `Nat`/`Int` arithmetic, intended for kernel evaluation (`decide`).

* `goodS3 r s` / `good112 r s` — the sound classifier (same as `Uniform/Classify.lean`).
* `residueOK` — the 2-adic part of a leaf: for the given low root `om`, comb data and digit
  `Z mod 2^nz`, the quotient `m mod 2^s` (`3^(f+1) m ≡ 3^f Sc − U(3ω²−1)/2`) passes the rule.
* `windowOK` — window certainty with all bounds as integers over powers of two.
-/

namespace Tetrahedral.LeafCheck

/-- `'def'` for `NotExc` (fuel = number of 4-strips allowed). -/
def goodS3 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, r, s =>
    if s < 2 then false
    else if r % 4 = 0 then (if r % 2 ^ s = 0 then false else goodS3 fuel (r / 4) (s - 2))
    else if r % 4 = 1 ∨ r % 4 = 2 then true
    else decide (3 ≤ s) && decide (r % 8 ≠ 7)

def good112 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, r, s =>
    if s < 2 then false
    else if r % 4 = 0 then (if r % 2 ^ s = 0 then false else good112 fuel (r / 4) (s - 2))
    else if r % 4 = 1 ∨ r % 4 = 3 then true
    else (decide (4 ≤ s) && decide (r % 16 ≠ 14)) || (decide (3 ≤ s) && decide (r % 8 = 2))

/-- rule codes: 0 A111, 1 B111, 2 A122, 3 L122a, 4 A112, 5 L112, 6 F236 -/
def ruleRes (rule m s : Nat) : Bool :=
  match rule with
  | 4 => good112 8 m s
  | 5 => good112 8 m s && decide (m % 2 = 0)
  | 3 => goodS3 8 m s && decide (2 ≤ s) && (decide (m % 4 = 0) || decide (m % 4 = 3))
  | _ => goodS3 8 m s

/-- inverse of `3^k` modulo `2^s` (by Fermat–Euler: `3^(2^(s-1)-1)` works, computed by `Nat.pow` mod). -/
def inv3pow (k s : Nat) : Nat := (3 ^ k) ^ (2 ^ (s - 1) - 1) % 2 ^ s

/-- 2-adic residue check of a leaf.  `U` is given as an integer; `om` the low root. -/
def residueOK (rule f Sc s : Nat) (U : Int) (om : Nat) (even : Bool) : Bool :=
  let M : Int := 2 ^ s
  let X : Int := (U * (3 * (om : Int) ^ 2 - 1)) / 2
  let num : Int := ((3 : Int) ^ f * Sc - X) % M
  let m : Nat := ((num * (inv3pow (f + 1) s : Int)) % M).toNat
  let _ := even
  ruleRes rule m s

end Tetrahedral.LeafCheck

namespace Tetrahedral.LeafCheck

/-- Upper window test, integers: with `W_hi = (nh + B·2^eF)/2^eF`, `τ₁ = T1/2^eT`, `g = S3/3`,
`j3 = j³` (an integer), checks `W_hi³/6 ≤ τ₁ − S3·j³/3 − 2^(-40)` after clearing denominators. -/
def upperOK (nh B eF T1 eT S3 j3 : Nat) : Bool :=
  decide (((nh + B * 2 ^ eF : Nat) : Int) ^ 3 * 2 ^ eT * 2 ^ 40
    ≤ ((6 * T1 * 2 ^ 40 : Nat) - (2 * S3 * j3 * 2 ^ (eT + 40) : Nat) - (6 * 2 ^ eT : Nat) : Int) * 2 ^ (3 * eF))

theorem upperOK_sound (nh B eF T1 eT S3 j3 : Nat) (h : upperOK nh B eF T1 eT S3 j3 = true) :
    (((nh + B * 2 ^ eF : Nat) : ℚ) / 2 ^ eF) ^ 3 / 6 ≤ (T1 : ℚ) / 2 ^ eT - S3 * j3 / 3 := by
  simp only [upperOK, decide_eq_true_eq] at h
  have hF : (0 : ℚ) < 2 ^ eF := by positivity
  have hT : (0 : ℚ) < 2 ^ eT := by positivity
  have h' : (((nh + B * 2 ^ eF : Nat) : ℚ)) ^ 3 * 2 ^ eT * 2 ^ 40
      ≤ ((6 * T1 * 2 ^ 40 : ℚ) - 2 * S3 * j3 * 2 ^ (eT + 40) - 6 * 2 ^ eT) * 2 ^ (3 * eF) := by
    have := (Int.cast_le (R := ℚ)).mpr h
    push_cast at this ⊢
    linarith
  set A : ℚ := ((nh + B * 2 ^ eF : Nat) : ℚ)
  set P : ℚ := 2 ^ eF
  set Tq : ℚ := 2 ^ eT
  have hE : (0 : ℚ) < 2 ^ 40 := by positivity
  have e1 : (2 : ℚ) ^ (3 * eF) = P ^ 3 := by rw [pow_mul, ← pow_mul, mul_comm, pow_mul]
  have e2 : (2 : ℚ) ^ (eT + 40) = Tq * 2 ^ 40 := pow_add 2 eT 40
  rw [e1, e2] at h'
  have hP3 : 0 < P ^ 3 := by positivity
  have key : A ^ 3 * (Tq * 2 ^ 40) ≤ (6 * T1 * 2 ^ 40 - 2 * S3 * j3 * (Tq * 2 ^ 40)) * P ^ 3 := by
    have e3 : (6 * T1 * 2 ^ 40 - 2 * S3 * j3 * (Tq * 2 ^ 40) - 6 * Tq) * P ^ 3
        = (6 * T1 * 2 ^ 40 - 2 * S3 * j3 * (Tq * 2 ^ 40)) * P ^ 3 - 6 * (Tq * P ^ 3) := by ring
    have e4 : A ^ 3 * Tq * 2 ^ 40 = A ^ 3 * (Tq * 2 ^ 40) := by ring
    have hp := mul_pos hT hP3
    rw [e3, e4] at h'
    linarith
  have lhs : (A / P) ^ 3 / 6 = A ^ 3 / (6 * P ^ 3) := by rw [div_pow]; ring
  have rhs : (T1 : ℚ) / Tq - S3 * j3 / 3
      = (6 * T1 * 2 ^ 40 - 2 * S3 * j3 * (Tq * 2 ^ 40)) / (6 * (Tq * 2 ^ 40)) := by
    have : Tq ≠ 0 := hT.ne'
    field_simp
    ring
  rw [lhs, rhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have k6 := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℚ) ≤ 6)
  calc A ^ 3 * (6 * (Tq * 2 ^ 40)) = 6 * (A ^ 3 * (Tq * 2 ^ 40)) := by ring
    _ ≤ 6 * ((6 * T1 * 2 ^ 40 - 2 * S3 * j3 * (Tq * 2 ^ 40)) * P ^ 3) := k6
    _ = (6 * T1 * 2 ^ 40 - 2 * S3 * j3 * (Tq * 2 ^ 40)) * (6 * P ^ 3) := by ring

end Tetrahedral.LeafCheck

namespace Tetrahedral.LeafCheck

/-- Lower window test: `W_lo³/6 ≥ τ₂ − (S3/3 + ln/ld)·j³ + 2^(-40)`, denominators cleared. -/
def lowerOK (nl B eF T2 eT S3 j3 ln ld : Nat) : Bool :=
  decide ((((6 * ld * T2 * 2 ^ 40 : Nat) : Int) - ((2 * S3 * ld + 6 * ln) * j3 * 2 ^ (eT + 40) : Nat)
      + (6 * ld * 2 ^ eT : Nat)) * 2 ^ (3 * eF)
    ≤ ((nl + B * 2 ^ eF : Nat) : Int) ^ 3 * ld * 2 ^ eT * 2 ^ 40)

theorem lowerOK_sound (nl B eF T2 eT S3 j3 ln ld : Nat) (hld : 0 < ld)
    (h : lowerOK nl B eF T2 eT S3 j3 ln ld = true) :
    (T2 : ℚ) / 2 ^ eT - (S3 / 3 + (ln : ℚ) / ld) * j3 + 1 / 2 ^ 40
      ≤ (((nl + B * 2 ^ eF : Nat) : ℚ) / 2 ^ eF) ^ 3 / 6 := by
  simp only [lowerOK, decide_eq_true_eq] at h
  have h' : ((6 * ld * T2 * 2 ^ 40 : ℚ) - (2 * S3 * ld + 6 * ln) * j3 * 2 ^ (eT + 40)
      + 6 * ld * 2 ^ eT) * 2 ^ (3 * eF)
      ≤ (((nl + B * 2 ^ eF : Nat) : ℚ)) ^ 3 * ld * 2 ^ eT * 2 ^ 40 := by
    have := (Int.cast_le (R := ℚ)).mpr h
    push_cast at this ⊢
    linarith
  set A : ℚ := ((nl + B * 2 ^ eF : Nat) : ℚ)
  set P : ℚ := 2 ^ eF
  set Tq : ℚ := 2 ^ eT
  have hP : 0 < P := by positivity
  have hT : 0 < Tq := by positivity
  have hE : (0 : ℚ) < 2 ^ 40 := by positivity
  have hL : (0 : ℚ) < ld := by exact_mod_cast hld
  have e1 : (2 : ℚ) ^ (3 * eF) = P ^ 3 := by rw [pow_mul, ← pow_mul, mul_comm, pow_mul]
  have e2 : (2 : ℚ) ^ (eT + 40) = Tq * 2 ^ 40 := pow_add 2 eT 40
  rw [e1, e2] at h'
  have hP3 : 0 < P ^ 3 := by positivity
  have lhs : (T2 : ℚ) / Tq - (S3 / 3 + (ln : ℚ) / ld) * j3 + 1 / 2 ^ 40
      = ((6 * ld * T2 * 2 ^ 40 : ℚ) - (2 * S3 * ld + 6 * ln) * j3 * (Tq * 2 ^ 40) + 6 * ld * Tq)
        / (6 * ld * Tq * 2 ^ 40) := by
    have : Tq ≠ 0 := hT.ne'
    have : (ld : ℚ) ≠ 0 := hL.ne'
    field_simp
    ring
  have rhs : (A / P) ^ 3 / 6 = A ^ 3 / (6 * P ^ 3) := by rw [div_pow]; ring
  rw [lhs, rhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have k6 := mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℚ) ≤ 6)
  calc ((6 * ld * T2 * 2 ^ 40 : ℚ) - (2 * S3 * ld + 6 * ln) * j3 * (Tq * 2 ^ 40) + 6 * ld * Tq)
        * (6 * P ^ 3)
      = 6 * (((6 * ld * T2 * 2 ^ 40 : ℚ) - (2 * S3 * ld + 6 * ln) * j3 * (Tq * 2 ^ 40)
        + 6 * ld * Tq) * P ^ 3) := by ring
    _ ≤ 6 * (A ^ 3 * ld * Tq * 2 ^ 40) := k6
    _ = A ^ 3 * (6 * ld * Tq * 2 ^ 40) := by ring

end Tetrahedral.LeafCheck
