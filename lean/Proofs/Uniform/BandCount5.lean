import Proofs.Uniform.BandGen

/-!
# Band density 34%: nine blocks in three zones

`D = 2^j`, `g = 4D`.  Zone 1 (gap `[50, 64)g³`): `H = 12D`, `x < 4D`, `m ∈ [123D², 144D²)`; `H = 14D`, `x < 2D`,
`m ∈ [58D², 95D²)`.  Zone 2: family A (`H = 16D`, `x < 16D`, `m < 256D²`) and lifts `x ∈ [16D, 17D)`, `m < 198D²`;
`x ∈ [17D, 18D)`, `m < 121D²`.  Zone 3 (`H = 24D`): B-blocks `x ∈ [0, 4D)`, `m < 487D²`; `x ∈ [4D, 8D)`, `m < 462D²`;
C-blocks `t ∈ [0, 4D)`, `m < 394D²`; `t ∈ [4D, 8D)`, `m < 263D²`.
For `j ≥ 4` the union has at least `7616 D³ = (34/100)·22400 D³` elements.
-/

namespace Tetrahedral

open Simplex

lemma sq_pow4 (j : ℕ) (hj : 1 ≤ j) : (2 ^ j) ^ 2 = 4 ^ (j - 1 + 1) := by
  rw [show j - 1 + 1 = j by omega, ← pow_mul, mul_comm, pow_mul]; norm_num

lemma good_lb (j a k : ℕ) (hj : 1 ≤ j) :
    5 * k * ((2 ^ j : ℕ) : ℤ) ^ 2 - 8 * k ≤ 6 * ((goodS (a * (2 ^ j) ^ 2) ((a + k) * (2 ^ j) ^ 2)).card : ℤ) := by
  have h := good_Ico a k (j - 1)
  rw [← sq_pow4 j hj] at h
  have : ((5 * (k * (2 ^ j) ^ 2) : ℕ) : ℤ) ≤ ((6 * (goodS (a * (2 ^ j) ^ 2) ((a + k) * (2 ^ j) ^ 2)).card + 8 * k : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at this ⊢; linarith

/-- Lower bound for a block of width `w·D`. -/
lemma blk_lb (j e h q xa w a k : ℕ) (hj : 1 ≤ j) (hh : 0 < h) (h1 : q * 2 ^ e ≤ xa)
    (h2 : xa + w * 2 ^ j ≤ (q + 1) * 2 ^ e) :
    (w : ℤ) * (2 ^ j : ℕ) * (5 * k * ((2 ^ j : ℕ) : ℤ) ^ 2 - 8 * k) ≤
      6 * ((blk (h * 2 ^ e) xa (xa + w * 2 ^ j) (a * (2 ^ j) ^ 2) ((a + k) * (2 ^ j) ^ 2)).card : ℤ) := by
  rw [blk_card e h q xa (xa + w * 2 ^ j) _ _ hh h1 h2, show xa + w * 2 ^ j - xa = w * 2 ^ j by omega]
  have g := good_lb j a k hj
  push_cast at g ⊢
  have hw : (0 : ℤ) ≤ (w : ℤ) * 2 ^ j := by positivity
  have := mul_le_mul_of_nonneg_left g hw
  linarith

/-- Lower bound for a C-type block of width `w·D`. -/
lemma blkC_lb (j e h ta w a k : ℕ) (hj : 1 ≤ j) (hh : 0 < h) (htb : ta + w * 2 ^ j ≤ 2 ^ e)
    (hk : 8 ≤ 5 * (2 ^ j) ^ 2) :
    ((w : ℤ) * (2 ^ j : ℕ) - 2) * (5 * k * ((2 ^ j : ℕ) : ℤ) ^ 2 - 8 * k) ≤
      18 * ((blkC e (h * 2 ^ e) ta (ta + w * 2 ^ j) (a * (2 ^ j) ^ 2) ((a + k) * (2 ^ j) ^ 2)).card : ℤ) := by
  rw [blkC_card e h ta (ta + w * 2 ^ j) _ _ hh htb]
  have g := good_lb j a k hj
  have hT := condC_Ico e ta (w * 2 ^ j)
  have hT3 : ((w * 2 ^ j : ℕ) : ℤ) - 2 ≤ 3 * (((Finset.Ico ta (ta + w * 2 ^ j)).filter (condC (2 ^ e))).card : ℤ) := by
    have : w * 2 ^ j ≤ 3 * (((Finset.Ico ta (ta + w * 2 ^ j)).filter (condC (2 ^ e))).card) + 2 := by omega
    have := (Nat.cast_le (α := ℤ)).mpr this; push_cast at this ⊢; linarith
  have hk' : (0 : ℤ) ≤ 5 * k * ((2 ^ j : ℕ) : ℤ) ^ 2 - 8 * k := by
    have : ((8 : ℕ) : ℤ) ≤ ((5 * (2 ^ j) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hk
    push_cast at this ⊢; nlinarith [Nat.zero_le k]
  push_cast at g hT3 hk' ⊢
  nlinarith

lemma forall_union {s t : Finset ℕ} {P : ℕ → Prop} (hs : ∀ n ∈ s, P n) (ht : ∀ n ∈ t, P n) :
    ∀ n ∈ s ∪ t, P n := by
  intro n hn; rcases Finset.mem_union.mp hn with h | h
  · exact hs n h
  · exact ht n h

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Uniform band density 34% (kernel-checked).**  For every `j ≥ 4`, with `D = 2^j`, `g = 4D`: at least
`7616 D³ = (34/100)·22400 D³` of the integers in `[50g³, 400g³)` are sums of at most seven tetrahedral numbers. -/
theorem band_density5 (j : ℕ) (hj : 4 ≤ j) :
    7616 * (2 ^ j) ^ 3 ≤
      ((Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  have hj1 : 1 ≤ j := by omega
  have hD16 : 16 ≤ 2 ^ j := by calc 16 = 2 ^ 4 := by norm_num
                                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hd : (16 : ℤ) ≤ (2 : ℤ) ^ j := by exact_mod_cast hD16
  have hd2 : (256 : ℤ) ≤ ((2 : ℤ) ^ j) ^ 2 := by nlinarith
  have hd3 : 256 * (2 : ℤ) ^ j ≤ ((2 : ℤ) ^ j) ^ 3 := by nlinarith
  have hd3' : 16 * ((2 : ℤ) ^ j) ^ 2 ≤ ((2 : ℤ) ^ j) ^ 3 := by nlinarith
  have p1 : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have p2 : (2 : ℤ) ^ (j + 2) = 4 * 2 ^ j := by ring
  have p3 : (2 : ℤ) ^ (j + 3) = 8 * 2 ^ j := by ring
  have p4 : (2 : ℤ) ^ (j + 4) = 16 * 2 ^ j := by ring
  have n1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have n2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
  have n3 : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
  have n4 : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
  set G12 := blk (3 * 2 ^ (j + 2)) (0) (0 + 4 * 2 ^ j) (123 * (2 ^ j) ^ 2) ((123 + 21) * (2 ^ j) ^ 2) with hG12
  set G14 := blk (7 * 2 ^ (j + 1)) (0) (0 + 2 * 2 ^ j) (58 * (2 ^ j) ^ 2) ((58 + 37) * (2 ^ j) ^ 2) with hG14
  set A := blk (1 * 2 ^ (j + 4)) (0) (0 + 16 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 256) * (2 ^ j) ^ 2) with hA
  set L1 := blk (1 * 2 ^ (j + 4)) (16 * 2 ^ j) (16 * 2 ^ j + 1 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 198) * (2 ^ j) ^ 2) with hL1
  set L2 := blk (1 * 2 ^ (j + 4)) (17 * 2 ^ j) (17 * 2 ^ j + 1 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 121) * (2 ^ j) ^ 2) with hL2
  set B1 := blk (3 * 2 ^ (j + 3)) (0) (0 + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 487) * (2 ^ j) ^ 2) with hB1
  set B2 := blk (3 * 2 ^ (j + 3)) (4 * 2 ^ j) (4 * 2 ^ j + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 462) * (2 ^ j) ^ 2) with hB2
  set C1 := blkC (j + 3) (3 * 2 ^ (j + 3)) (0) (0 + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 394) * (2 ^ j) ^ 2) with hC1
  set C2 := blkC (j + 3) (3 * 2 ^ (j + 3)) (4 * 2 ^ j) (4 * 2 ^ j + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 263) * (2 ^ j) ^ 2) with hC2
  have rG12 : ∀ n ∈ G12, (3204 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 12 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (10624 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 36 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (3 * 2 ^ (j + 2)) (0) (0 + 4 * 2 ^ j) (123 * (2 ^ j) ^ 2) ((123 + 21) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rG14 : ∀ n ∈ G14, (3556 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 14 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (12254 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 42 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (7 * 2 ^ (j + 1)) (0) (0 + 2 * 2 ^ j) (58 * (2 ^ j) ^ 2) ((58 + 37) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rA : ∀ n ∈ A, (4096 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 16 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (40960 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 48 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (1 * 2 ^ (j + 4)) (0) (0 + 16 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 256) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rL1 : ∀ n ∈ L1, (4096 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 16 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (41444 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 48 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (1 * 2 ^ (j + 4)) (16 * 2 ^ j) (16 * 2 ^ j + 1 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 198) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rL2 : ∀ n ∈ L2, (4096 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 16 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (41424 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 48 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (1 * 2 ^ (j + 4)) (17 * 2 ^ j) (17 * 2 ^ j + 1 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 121) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rB1 : ∀ n ∈ B1, (13824 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (76792 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 72 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (3 * 2 ^ (j + 3)) (0) (0 + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 487) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rB2 : ∀ n ∈ B2, (13824 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (76784 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 72 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blk_range (3 * 2 ^ (j + 3)) (4 * 2 ^ j) (4 * 2 ^ j + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 462) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rC1 : ∀ n ∈ C1, (13824 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (76752 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 72 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blkC_range (j + 3) (3 * 2 ^ (j + 3)) (0) (0 + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 394) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have rC2 : ∀ n ∈ C2, (13824 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j ≤ n ∧
      3 * (n : ℤ) < (76792 : ℤ) * ((2 : ℤ) ^ j) ^ 3 - 72 * 2 ^ j := by
    intro n hn
    obtain ⟨h1, h2⟩ := blkC_range (j + 3) (3 * 2 ^ (j + 3)) (4 * 2 ^ j) (4 * 2 ^ j + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 263) * (2 ^ j) ^ 2) n hn
    push_cast at h1 h2
    simp only [p1, p2, p3, p4] at h1 h2
    constructor <;> nlinarith
  have sG12 : ∀ n ∈ G12, SumOfAtMost 3 7 n := blk_seven (3 * 2 ^ (j + 2)) (0) (0 + 4 * 2 ^ j) (123 * (2 ^ j) ^ 2) ((123 + 21) * (2 ^ j) ^ 2) (by rw [n2]; nlinarith)
  have sG14 : ∀ n ∈ G14, SumOfAtMost 3 7 n := blk_seven (7 * 2 ^ (j + 1)) (0) (0 + 2 * 2 ^ j) (58 * (2 ^ j) ^ 2) ((58 + 37) * (2 ^ j) ^ 2) (by rw [n1]; nlinarith)
  have sA : ∀ n ∈ A, SumOfAtMost 3 7 n := blk_seven (1 * 2 ^ (j + 4)) (0) (0 + 16 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 256) * (2 ^ j) ^ 2) (by rw [n4]; nlinarith)
  have sL1 : ∀ n ∈ L1, SumOfAtMost 3 7 n := blk_seven (1 * 2 ^ (j + 4)) (16 * 2 ^ j) (16 * 2 ^ j + 1 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 198) * (2 ^ j) ^ 2) (by rw [n4]; nlinarith)
  have sL2 : ∀ n ∈ L2, SumOfAtMost 3 7 n := blk_seven (1 * 2 ^ (j + 4)) (17 * 2 ^ j) (17 * 2 ^ j + 1 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 121) * (2 ^ j) ^ 2) (by rw [n4]; nlinarith)
  have sB1 : ∀ n ∈ B1, SumOfAtMost 3 7 n := blk_seven (3 * 2 ^ (j + 3)) (0) (0 + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 487) * (2 ^ j) ^ 2) (by rw [n3]; nlinarith)
  have sB2 : ∀ n ∈ B2, SumOfAtMost 3 7 n := blk_seven (3 * 2 ^ (j + 3)) (4 * 2 ^ j) (4 * 2 ^ j + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 462) * (2 ^ j) ^ 2) (by rw [n3]; nlinarith)
  have sC1 : ∀ n ∈ C1, SumOfAtMost 3 7 n := blkC_seven (j + 3) (3 * 2 ^ (j + 3)) (0) (0 + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 394) * (2 ^ j) ^ 2) (by rw [n3]; nlinarith)
  have sC2 : ∀ n ∈ C2, SumOfAtMost 3 7 n := blkC_seven (j + 3) (3 * 2 ^ (j + 3)) (4 * 2 ^ j) (4 * 2 ^ j + 4 * 2 ^ j) (0 * (2 ^ j) ^ 2) ((0 + 263) * (2 ^ j) ^ 2) (by rw [n3]; nlinarith)
  -- zone 1
  have d_G : Disjoint G12 G14 := disjoint_of_bounds _ _ _ _ (fun n hn => (rG12 n hn).2) (fun n hn => (rG14 n hn).1) (by nlinarith)
  -- zone 2
  have hAeq : A = blk (1 * 2 ^ (j + 4)) 0 (2 ^ (j + 4)) 0 ((2 ^ (j + 4)) ^ 2) := by
    rw [hA]; congr 1 <;> ring
  have d_AL1 : Disjoint A L1 := by
    rw [hAeq, hL1]; exact blk_lift_disj (j + 4) _ _ _ _ (by omega) (by rw [n4]) (by rw [n4]; omega)
  have d_AL2 : Disjoint A L2 := by
    rw [hAeq, hL2]; exact blk_lift_disj (j + 4) _ _ _ _ (by omega) (by rw [n4]; omega) (by rw [n4]; omega)
  have d_L : Disjoint L1 L2 := by
    rw [hL1, hL2]; exact blk_disj_win (j + 4) 1 1 _ _ _ _ _ _ _ _ (by rw [n4]; omega) (by omega) (by rw [n4]; omega)
  -- zone 3
  have d_B : Disjoint B1 B2 := by
    rw [hB1, hB2]; exact blk_disj_win (j + 3) 3 0 _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [n3]; omega)
  have d_C : Disjoint C1 C2 := by
    rw [hC1, hC2]; exact blkC_disj (j + 3) 3 _ _ _ _ _ _ _ _ (by omega) (by rw [n3]; omega)
  have d_B1C1 : Disjoint B1 C1 := by rw [hB1, hC1]; exact blk_blkC_disj (j + 3) _ _ _ _ _ _ _ _ (by rw [n3]; omega) (by rw [n3]; omega)
  have d_B1C2 : Disjoint B1 C2 := by rw [hB1, hC2]; exact blk_blkC_disj (j + 3) _ _ _ _ _ _ _ _ (by rw [n3]; omega) (by rw [n3]; omega)
  have d_B2C1 : Disjoint B2 C1 := by rw [hB2, hC1]; exact blk_blkC_disj (j + 3) _ _ _ _ _ _ _ _ (by rw [n3]; omega) (by rw [n3]; omega)
  have d_B2C2 : Disjoint B2 C2 := by rw [hB2, hC2]; exact blk_blkC_disj (j + 3) _ _ _ _ _ _ _ _ (by rw [n3]; omega) (by rw [n3]; omega)
  set Z1 := G12 ∪ G14
  set Z2 := A ∪ L1 ∪ L2
  set Z3 := B1 ∪ B2 ∪ C1 ∪ C2
  have uZ1 : ∀ n ∈ Z1, 3 * (n : ℤ) < 3 * (4085 * ((2 : ℤ) ^ j) ^ 3 - 16 * 2 ^ j) :=
    forall_union (fun n hn => by have := (rG12 n hn).2; nlinarith) (fun n hn => by have := (rG14 n hn).2; nlinarith)
  have lZ2 : ∀ n ∈ Z2, 4096 * ((2 : ℤ) ^ j) ^ 3 - 16 * 2 ^ j ≤ n :=
    forall_union (forall_union (fun n hn => (rA n hn).1) (fun n hn => (rL1 n hn).1)) (fun n hn => (rL2 n hn).1)
  have uZ2 : ∀ n ∈ Z2, 3 * (n : ℤ) < 3 * (13815 * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j) :=
    forall_union (forall_union (fun n hn => by have := (rA n hn).2; nlinarith) (fun n hn => by have := (rL1 n hn).2; nlinarith))
      (fun n hn => by have := (rL2 n hn).2; nlinarith)
  have lZ3 : ∀ n ∈ Z3, 13824 * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j ≤ n :=
    forall_union (forall_union (forall_union (fun n hn => (rB1 n hn).1) (fun n hn => (rB2 n hn).1)) (fun n hn => (rC1 n hn).1))
      (fun n hn => (rC2 n hn).1)
  have d12 : Disjoint Z1 Z2 := disjoint_of_bounds _ _ _ _ uZ1 lZ2 (by nlinarith)
  have uZ12 : ∀ n ∈ Z1 ∪ Z2, 3 * (n : ℤ) < 3 * (13815 * ((2 : ℤ) ^ j) ^ 3 - 24 * 2 ^ j) :=
    forall_union (fun n hn => by have := uZ1 n hn; nlinarith) uZ2
  have d123 : Disjoint (Z1 ∪ Z2) Z3 := disjoint_of_bounds _ _ _ _ uZ12 lZ3 (by nlinarith)
  -- every element lies in the band and is a sum of seven
  have sub : Z1 ∪ Z2 ∪ Z3 ⊆ (Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro n hn
    have lo : (3200 : ℤ) * ((2 : ℤ) ^ j) ^ 3 ≤ n ∧ (n : ℤ) < 25600 * ((2 : ℤ) ^ j) ^ 3 ∧ SumOfAtMost 3 7 n := by
      rcases Finset.mem_union.mp hn with hn | hn
      · rcases Finset.mem_union.mp hn with hn | hn
        · rcases Finset.mem_union.mp hn with hn | hn
          · exact ⟨by have := (rG12 n hn).1; nlinarith, by have := (rG12 n hn).2; nlinarith, sG12 n hn⟩
          · exact ⟨by have := (rG14 n hn).1; nlinarith, by have := (rG14 n hn).2; nlinarith, sG14 n hn⟩
        · rcases Finset.mem_union.mp hn with hn | hn
          · rcases Finset.mem_union.mp hn with hn | hn
            · exact ⟨by have := (rA n hn).1; nlinarith, by have := (rA n hn).2; nlinarith, sA n hn⟩
            · exact ⟨by have := (rL1 n hn).1; nlinarith, by have := (rL1 n hn).2; nlinarith, sL1 n hn⟩
          · exact ⟨by have := (rL2 n hn).1; nlinarith, by have := (rL2 n hn).2; nlinarith, sL2 n hn⟩
      · rcases Finset.mem_union.mp hn with hn | hn
        · rcases Finset.mem_union.mp hn with hn | hn
          · rcases Finset.mem_union.mp hn with hn | hn
            · exact ⟨by have := (rB1 n hn).1; nlinarith, by have := (rB1 n hn).2; nlinarith, sB1 n hn⟩
            · exact ⟨by have := (rB2 n hn).1; nlinarith, by have := (rB2 n hn).2; nlinarith, sB2 n hn⟩
          · exact ⟨by have := (rC1 n hn).1; nlinarith, by have := (rC1 n hn).2; nlinarith, sC1 n hn⟩
        · exact ⟨by have := (rC2 n hn).1; nlinarith, by have := (rC2 n hn).2; nlinarith, sC2 n hn⟩
    obtain ⟨l1, l2, l3⟩ := lo
    simp only [Finset.mem_filter, Finset.mem_Ico]
    push_cast at l1 l2
    exact ⟨⟨by exact_mod_cast l1, by exact_mod_cast l2⟩, l3⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12] at hc
  have cZ1 : Z1.card = G12.card + G14.card := Finset.card_union_of_disjoint d_G
  have cZ2 : Z2.card = A.card + L1.card + L2.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d_AL2, d_L⟩), Finset.card_union_of_disjoint d_AL1]
  have cZ3 : Z3.card = B1.card + B2.card + C1.card + C2.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d_B1C2, d_B2C2⟩, d_C⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d_B1C1, d_B2C1⟩), Finset.card_union_of_disjoint d_B]
  rw [cZ1, cZ2, cZ3] at hc
  have bG12 := blk_lb j (j + 2) 3 0 (0) 4 123 21 hj1 (by norm_num) (by rw [n2]; omega) (by rw [n2]; omega)
  have bG14 := blk_lb j (j + 1) 7 0 (0) 2 58 37 hj1 (by norm_num) (by rw [n1]; omega) (by rw [n1]; omega)
  have bA := blk_lb j (j + 4) 1 0 (0) 16 0 256 hj1 (by norm_num) (by rw [n4]; omega) (by rw [n4]; omega)
  have bL1 := blk_lb j (j + 4) 1 1 (16 * 2 ^ j) 1 0 198 hj1 (by norm_num) (by rw [n4]; omega) (by rw [n4]; omega)
  have bL2 := blk_lb j (j + 4) 1 1 (17 * 2 ^ j) 1 0 121 hj1 (by norm_num) (by rw [n4]; omega) (by rw [n4]; omega)
  have bB1 := blk_lb j (j + 3) 3 0 (0) 4 0 487 hj1 (by norm_num) (by rw [n3]; omega) (by rw [n3]; omega)
  have bB2 := blk_lb j (j + 3) 3 0 (4 * 2 ^ j) 4 0 462 hj1 (by norm_num) (by rw [n3]; omega) (by rw [n3]; omega)
  have bC1 := blkC_lb j (j + 3) 3 (0) 4 0 394 hj1 (by norm_num) (by rw [n3]; omega) (by nlinarith)
  have bC2 := blkC_lb j (j + 3) 3 (4 * 2 ^ j) 4 0 263 hj1 (by norm_num) (by rw [n3]; omega) (by nlinarith)
  rw [← hG12] at bG12; rw [← hG14] at bG14; rw [← hA] at bA; rw [← hL1] at bL1; rw [← hL2] at bL2
  rw [← hB1] at bB1; rw [← hB2] at bB2; rw [← hC1] at bC1; rw [← hC2] at bC2
  have hcz : ((G12.card + G14.card + (A.card + L1.card + L2.card) + (B1.card + B2.card + C1.card + C2.card) : ℕ) : ℤ) ≤
      (((Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card : ℤ) := by
    exact_mod_cast hc
  push_cast at bG12 bG14 bA bL1 bL2 bB1 bB2 bC1 bC2 hcz
  have goal : ((7616 * (2 ^ j) ^ 3 : ℕ) : ℤ) ≤
      (((Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card : ℤ) := by
    rw [show ((7616 * (2 ^ j) ^ 3 : ℕ) : ℤ) = 7616 * ((2 : ℤ) ^ j) ^ 3 by push_cast; ring]
    generalize (((Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card : ℤ) = Ctot at hcz ⊢
    generalize (2 : ℤ) ^ j = d at bG12 bG14 bA bL1 bL2 bB1 bB2 bC1 bC2 hd3 hd3' ⊢
    ring_nf at bG12 bG14 bA bL1 bL2 bB1 bB2 bC1 bC2 hd3 hd3' ⊢
    linarith
  exact_mod_cast goal
end Tetrahedral
