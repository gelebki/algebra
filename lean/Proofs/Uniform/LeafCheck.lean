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
