import Proofs.Uniform.Classify

/-!
# Rule application from residue data

Each accepted certificate case of `research/sevens/cover/rules.py` has a theorem here whose
hypotheses are exactly what the certificate checker establishes: the decomposition of `n`,
the size bound, and residues of `m` (`m % 2^s = r` with the sound classifier, `m % 3`, `m % 4`).
-/

namespace Tetrahedral

open Simplex

/-- A111: centres `h,h,h`, `m ≤ h²`. -/
theorem apply_A111 (n h w m s r : ℕ) (hr : m % 2 ^ s = r) (hd : defS3 r s = true)
    (hb : m ≤ h ^ 2) (hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n :=
  seven_A n h w m (notExc_of_defS3 s r m hd hr) hb hn

/-- B111: centres `h,h,h`, `m % 3 ≠ 1`, `5m ≤ 6h²`. -/
theorem apply_B111 (n h w m s r : ℕ) (hr : m % 2 ^ s = r) (hd : defS3 r s = true)
    (h3 : m % 3 ≠ 1) (hb : 5 * m ≤ 6 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 6 * (h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n :=
  seven_B n h w m (notExc_of_defS3 s r m hd hr) h3 hb hn

/-- A122: centres `h,2h,2h`, `m ≤ h²`. -/
theorem apply_A122 (n h w m s r : ℕ) (hr : m % 2 ^ s = r) (hd : defS3 r s = true)
    (hb : m ≤ h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (h + 1).choose 3 + 4 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n :=
  seven_122_small n h w m (notExc_of_defS3 s r m hd hr) hb hn

/-- L122a: centres `h,2h,2h`, `m % 4 ∈ {0,3}`, `m ≤ 3h²`. -/
theorem apply_L122a (n h w m s r : ℕ) (hs : 2 ≤ s) (hr : m % 2 ^ s = r)
    (hd : defS3 r s = true) (h4 : r % 4 = 0 ∨ r % 4 = 3) (hb : m ≤ 3 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (h + 1).choose 3 + 4 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  have hm4 : m % 4 = r % 4 := by
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
    rw [← hr, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm, Nat.mod_mul_right_mod]
  exact seven_122 n h w m (notExc_of_defS3 s r m hd hr) (by omega) hb hn

/-- A112: centres `h,h,2h`, `m ≤ h²`. -/
theorem apply_A112 (n h w m s r : ℕ) (hr : m % 2 ^ s = r) (hd : def112 r s = true)
    (hb : m ≤ h ^ 2)
    (hn : n = (w + 1).choose 3 + 4 * (h + 1).choose 3 + 2 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n :=
  seven_112_small n h w m (notExc2_of_def112 s r m hd hr) hb hn

/-- L112: centres `h,h,2h`, `m` even, `2m ≤ 3h²`. -/
theorem apply_L112 (n h w m s r : ℕ) (hs : 1 ≤ s) (hr : m % 2 ^ s = r)
    (hd : def112 r s = true) (h2 : r % 2 = 0) (hb : 2 * m ≤ 3 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 4 * (h + 1).choose 3 + 2 * (2 * h + 1).choose 3 + h * m) :
    SumOfAtMost 3 7 n := by
  have hm2 : m % 2 = r % 2 := by
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    rw [← hr, pow_succ, Nat.mod_mul_left_mod]
  exact seven_112 n h w m (notExc2_of_def112 s r m hd hr) (by omega) hb hn

/-- F236: centres `2h,3h,6h`, `m % 3 ≠ 1`, `m ≤ 8h²`. -/
theorem apply_F236 (n h w m s r : ℕ) (hr : m % 2 ^ s = r) (hd : defS3 r s = true)
    (h3 : m % 3 ≠ 1) (hb : m ≤ 8 * h ^ 2)
    (hn : n = (w + 1).choose 3 + 2 * (2 * h + 1).choose 3 + 2 * (3 * h + 1).choose 3
      + 2 * (6 * h + 1).choose 3 + h * m) : SumOfAtMost 3 7 n :=
  seven_236 n h w m (notExc_of_defS3 s r m hd hr) h3 hb hn

end Tetrahedral
