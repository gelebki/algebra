import Proofs.TetrahedralTwelve

/-!
# Every natural number is a sum of at most 12 tetrahedral numbers

`twelve_large` covers `n ≥ 329019`. For smaller `n`, subtract the largest tetrahedral number
`C(j, 3) ≤ n`; the remainder is less than the gap `C(j, 2) ≤ C(127, 2) = 8001`. Every number
below 8001 is a sum of at most 11 tetrahedral numbers, checked by Lean's kernel with a greedy
search that is proved sound.
-/

namespace Tetrahedral

open Simplex

/-- Tetrahedral numbers C(y+3, 3) for y = 36, …, 0 (largest first). -/
def tetsSmall : List ℕ := [9139, 8436, 7770, 7140, 6545, 5984, 5456, 4960, 4495, 4060, 3654, 3276, 2925, 2600, 2300, 2024, 1771, 1540, 1330, 1140, 969, 816, 680, 560, 455, 364, 286, 220, 165, 120, 84, 56, 35, 20, 10, 4, 1]

lemma tetsSmall_eq : tetsSmall = (List.range 37).reverse.map (entry 3) := by decide +kernel

/-- Greedy search with fuel: `ts` descending, remaining `n`, at most `s` more terms. -/
def greedyF : ℕ → List ℕ → ℕ → ℕ → Bool
  | _, _, 0, _ => true
  | 0, _, _ + 1, _ => false
  | _ + 1, [], _ + 1, _ => false
  | f + 1, t :: ts, n + 1, s =>
    if t ≤ n + 1 then (match s with
      | 0 => false
      | s + 1 => greedyF f (t :: ts) (n + 1 - t) s)
    else greedyF f ts (n + 1) s

theorem greedyF_sound : ∀ (f : ℕ) (ts : List ℕ) (n s : ℕ), greedyF f ts n s = true →
    ∃ l : List ℕ, l.length ≤ s ∧ (∀ v ∈ l, v ∈ ts) ∧ l.sum = n := by
  intro f
  induction f with
  | zero =>
    intro ts n s h
    rcases n with _ | n
    · exact ⟨[], by simp, by simp, by simp⟩
    · simp [greedyF] at h
  | succ f ih =>
    intro ts n s h
    rcases n with _ | n
    · exact ⟨[], by simp, by simp, by simp⟩
    rcases ts with _ | ⟨t, ts⟩
    · simp [greedyF] at h
    simp only [greedyF] at h
    split_ifs at h with ht
    · rcases s with _ | s
      · simp at h
      · obtain ⟨l, hl, hm, hs⟩ := ih (t :: ts) (n + 1 - t) s h
        refine ⟨t :: l, by simp; omega, ?_, by simp [hs]; omega⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simp
        · exact hm v hv
    · obtain ⟨l, hl, hm, hs⟩ := ih ts (n + 1) s h
      exact ⟨l, hl, fun v hv => List.mem_cons_of_mem _ (hm v hv), hs⟩

def allBelow' (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow' f k

lemma allBelow'_spec (f : ℕ → Bool) (N : ℕ) (h : allBelow' f N = true) : ∀ k < N, f k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    simp only [allBelow', Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

set_option maxRecDepth 100000 in
lemma remainders_ok : allBelow' (fun r => greedyF 100 tetsSmall r 11) 8001 = true := by
  decide +kernel

/-- Every `r < 8001` is a sum of at most 11 tetrahedral numbers (kernel-checked). -/
lemma eleven_below (r : ℕ) (hr : r < 8001) : SumOfAtMost 3 11 r := by
  obtain ⟨l, hl, hm, hs⟩ := greedyF_sound 100 tetsSmall r 11 (allBelow'_spec _ _ remainders_ok r hr)
  refine ⟨l, hl, fun v hv => ?_, hs⟩
  have := hm v hv
  rw [tetsSmall_eq] at this
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at this
  obtain ⟨i, -, rfl⟩ := this
  exact (isEntry_iff 3 _).mpr ⟨i, rfl⟩

/-- Below 329019, subtracting the largest tetrahedral number leaves less than 8001. -/
lemma largest_step (n : ℕ) (h1 : 1 ≤ n) (hn : n < 329019) :
    ∃ j, 3 ≤ j ∧ j.choose 3 ≤ n ∧ n - j.choose 3 < 8001 := by
  classical
  set P : ℕ → Prop := fun j => j.choose 3 ≤ n with hP
  have hP3 : P 3 := by simp only [hP, Nat.choose_self]; omega
  set j := Nat.findGreatest P 127 with hj
  have hj3 : 3 ≤ j := Nat.le_findGreatest (by norm_num) hP3
  have hPj : P j := Nat.findGreatest_spec (m := 3) (by norm_num) hP3
  have hj127 : j ≤ 127 := Nat.findGreatest_le 127
  refine ⟨j, hj3, hPj, ?_⟩
  have hnext : n < (j + 1).choose 3 := by
    rcases Nat.lt_or_ge j 127 with hlt | hge
    · have := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (by omega : j + 1 ≤ 127)
      simp only [hP, not_le] at this
      exact this
    · have : j = 127 := by omega
      rw [this]
      have : (127 + 1 : ℕ).choose 3 = 341376 := by
        rw [show (127 + 1 : ℕ) = 125 + 3 from rfl, ← entry_eq]; decide +kernel
      omega
  have hpascal : (j + 1).choose 3 = j.choose 2 + j.choose 3 := Nat.choose_succ_succ' j 2
  have hgap : j.choose 2 ≤ 8001 := by
    calc j.choose 2 ≤ (127 : ℕ).choose 2 := Nat.choose_le_choose 2 hj127
      _ = 8001 := by rw [show (127 : ℕ) = 125 + 2 from rfl, ← entry_eq]; decide +kernel
  omega

theorem twelve_small (n : ℕ) (hn : n < 329019) : SumOfAtMost 3 12 n := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · exact ⟨[], by simp, by simp, by simp⟩
  obtain ⟨j, hj3, hle, hlt⟩ := largest_step n h1 hn
  have hone : SumOfAtMost 3 1 (j.choose 3) := ⟨[j.choose 3], by simp, by
    intro v hv; simp at hv; subst hv; exact ⟨j, hj3, rfl⟩, by simp⟩
  have := SumOfAtMost.add' hone (eleven_below (n - j.choose 3) hlt)
  rw [show 1 + 11 = 12 by norm_num, show j.choose 3 + (n - j.choose 3) = n by omega] at this
  exact this

/-- **Every natural number is a sum of at most 12 tetrahedral numbers.** -/
theorem twelve (n : ℕ) : SumOfAtMost 3 12 n := by
  rcases Nat.lt_or_ge n 329019 with h | h
  · exact twelve_small n h
  · exact twelve_large n h

end Tetrahedral

#print axioms Tetrahedral.twelve
