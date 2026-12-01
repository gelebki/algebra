import Mathlib

/-!
# Sums of simplex numbers (rows of the table)

Row `k` of the table consists of the `k`-simplex numbers `C(j, k)` with `j ≥ k`:
row 2 = triangular numbers 1, 3, 6, 10, …, row 3 = tetrahedral numbers 1, 4, 10, 20, …

`SumOfAtMost k s n` says that `n` is a sum of at most `s` entries of row `k`
(repetitions allowed). OEIS A356037 asks for the least `s` that works for every `n`:
1, 3, 5, 8, 10, 13, 15, 15, 19, 25, … (only `k = 1, 2` are proved; `k = 3` is Pollock's
conjecture).

This file provides:
* the definitions, and a decision procedure `canSum` proved correct, so that concrete
  instances are checked by `decide`;
* lower bounds for specific rows (17 needs 5 tetrahedral numbers, 64 needs 8 pentatope numbers);
* a lower bound for **every** row: `(k+1)·⌊k/2⌋ + k` needs at least `k + ⌊k/2⌋` entries of row `k`.
-/

namespace Simplex

/-- `x` is an entry of row `k`: `x = C(j, k)` for some `j ≥ k`. -/
def IsEntry (k x : ℕ) : Prop := ∃ j, k ≤ j ∧ x = j.choose k

/-- `n` is a sum of at most `s` entries of row `k`. -/
def SumOfAtMost (k s n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ s ∧ (∀ x ∈ l, IsEntry k x) ∧ l.sum = n

/-! ### A decision procedure -/

/-- Entry number `i` of row `k` (i = 0, 1, 2, …), computed by a kernel-friendly product formula. -/
def entry (k i : ℕ) : ℕ := (i + k).descFactorial k / k.factorial

lemma entry_eq (k i : ℕ) : entry k i = (i + k).choose k := by
  rw [entry, Nat.choose_eq_descFactorial_div_factorial]

lemma isEntry_iff (k x : ℕ) : IsEntry k x ↔ ∃ i, x = entry k i := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j - k, by rw [entry_eq, Nat.sub_add_cancel hj]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + k, by omega, entry_eq k i⟩

/-- For `k ≥ 1`, entry number `i` is at least `i + 1`. -/
lemma le_entry (k i : ℕ) (hk : 1 ≤ k) : i + 1 ≤ entry k i := by
  rw [entry_eq, ← Nat.choose_symm_add]
  calc i + 1 = (i + 1).choose i := (Nat.choose_succ_self_right i).symm
    _ ≤ (i + k).choose i := Nat.choose_le_choose i (by omega)

/-- Every entry `≤ n` already occurs among the first `n + 1` entries. -/
lemma small_index (k i n : ℕ) (h : entry k i ≤ n) : ∃ i' ≤ n, entry k i' = entry k i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, Nat.zero_le _, by simp [entry_eq]⟩
  · exact ⟨i, by have := le_entry k i hk; omega, rfl⟩

/-- Search with a fixed list `es` of allowed summands. -/
def go (es : List ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 0
  | s + 1, n => n == 0 || es.any (fun x => decide (x ≤ n) && go es s (n - x))

theorem go_iff (es : List ℕ) (s n : ℕ) :
    go es s n = true ↔ ∃ l : List ℕ, l.length ≤ s ∧ (∀ x ∈ l, x ∈ es) ∧ l.sum = n := by
  induction s generalizing n with
  | zero =>
    simp only [go, beq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨[], by simp, by simp, by simp⟩
    · rintro ⟨l, hl, -, rfl⟩
      simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
  | succ s ih =>
    simp only [go, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨x, hx, hxn, h⟩)
      · exact ⟨[], by simp, by simp, by simp⟩
      · obtain ⟨l, hl, hmem, hsum⟩ := (ih _).mp h
        refine ⟨x :: l, by simp; omega, ?_, by simp [hsum]; omega⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hmem y hy
    · rintro ⟨l, hl, hmem, hsum⟩
      rcases l with _ | ⟨x, l⟩
      · left
        simpa using hsum.symm
      · right
        have hsum' : x + l.sum = n := by simpa using hsum
        exact ⟨x, hmem x (by simp), by omega, (ih _).mpr ⟨l, by simp at hl; omega,
          fun y hy => hmem y (by simp [hy]), by omega⟩⟩

/-- The entries of row `k` that are at most `n`. -/
def entriesUpTo (k n : ℕ) : List ℕ := ((List.range (n + 1)).map (entry k)).filter (· ≤ n)

lemma mem_entriesUpTo (k n x : ℕ) : x ∈ entriesUpTo k n ↔ IsEntry k x ∧ x ≤ n := by
  simp only [entriesUpTo, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq,
    isEntry_iff]
  constructor
  · rintro ⟨⟨i, -, rfl⟩, hx⟩
    exact ⟨⟨i, rfl⟩, hx⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩
    obtain ⟨i', hi', he⟩ := small_index k i n hx
    exact ⟨⟨i', by omega, he⟩, hx⟩

/-- The decision procedure: search over the entries `≤ n`. -/
def canSum (k s n : ℕ) : Bool := go (entriesUpTo k n) s n

theorem canSum_iff (k s n : ℕ) : canSum k s n = true ↔ SumOfAtMost k s n := by
  rw [canSum, go_iff]
  constructor
  · rintro ⟨l, hl, hmem, hsum⟩
    exact ⟨l, hl, fun x hx => ((mem_entriesUpTo k n x).mp (hmem x hx)).1, hsum⟩
  · rintro ⟨l, hl, hent, hsum⟩
    refine ⟨l, hl, fun x hx => (mem_entriesUpTo k n x).mpr ⟨hent x hx, ?_⟩, hsum⟩
    rw [← hsum]
    exact List.le_sum_of_mem hx

instance (k s n : ℕ) : Decidable (SumOfAtMost k s n) :=
  decidable_of_iff _ (canSum_iff k s n)

/-! ### Specific rows -/

/-- Row 3 (tetrahedral numbers): 17 is not a sum of 4, so Pollock's 5 cannot be improved. -/
theorem seventeen_needs_five : ¬ SumOfAtMost 3 4 17 ∧ SumOfAtMost 3 5 17 := by
  decide

/-- Row 4 (pentatope numbers): 64 is not a sum of 7, so A356037(4) ≥ 8. -/
theorem sixtyfour_needs_eight : ¬ SumOfAtMost 4 7 64 ∧ SumOfAtMost 4 8 64 := by
  decide

/-! ### A lower bound for every row -/

/-- Below `C(k+2, 2)`, the only entries of row `k ≥ 1` are `1` and `k + 1`. -/
lemma entry_cases {k x : ℕ} (hk : 1 ≤ k) (hx : IsEntry k x) (hlt : x < (k + 2).choose 2) :
    x = 1 ∨ x = k + 1 := by
  obtain ⟨j, hj, rfl⟩ := hx
  rcases Nat.lt_or_ge j (k + 2) with h | h
  · rcases (show j = k ∨ j = k + 1 by omega) with rfl | rfl
    · left; simp
    · right; simp [Nat.choose_succ_self_right]
  · exfalso
    have h1 : (k + 2).choose k ≤ j.choose k := Nat.choose_le_choose k h
    rw [Nat.choose_symm_of_eq_add (by omega : k + 2 = k + 2)] at h1
    omega

/-- A list of 1's and (k+1)'s has `a` copies of `k+1` and `b` ones. -/
lemma split_list {k : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x = 1 ∨ x = k + 1) :
    ∃ a b : ℕ, l.length = a + b ∧ l.sum = a * (k + 1) + b := by
  induction l with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨a, b, hlen, hsum⟩ := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with rfl | rfl
    · exact ⟨a, b + 1, by simp [hlen]; omega, by simp [hsum]; ring⟩
    · exact ⟨a + 1, b, by simp [hlen]; omega, by simp [hsum]; ring⟩

/-- **Every row**: `n₀ = (k+1)·⌊k/2⌋ + k` is not a sum of fewer than `k + ⌊k/2⌋` entries of row `k`.
Hence A356037(k) ≥ k + ⌊k/2⌋ for all `k ≥ 1`. -/
theorem lower_bound_all_rows (k : ℕ) (hk : 1 ≤ k) :
    ¬ SumOfAtMost k (k + k / 2 - 1) ((k + 1) * (k / 2) + k) := by
  rintro ⟨l, hl, hent, hsum⟩
  set h := k / 2 with hh
  have hn0 : (k + 1) * h + k < (k + 2).choose 2 := by
    rw [Nat.choose_two_right]
    rw [show k + 2 - 1 = k + 1 by omega, Nat.lt_iff_add_one_le,
      Nat.le_div_iff_mul_le (by norm_num)]
    have h2 : 2 * h ≤ k := by omega
    nlinarith [Nat.mul_le_mul_left (k + 1) h2]
  have hcases : ∀ x ∈ l, x = 1 ∨ x = k + 1 := by
    intro x hx
    apply entry_cases hk (hent x hx)
    have : x ≤ l.sum := List.le_sum_of_mem hx
    omega
  obtain ⟨a, b, hlen, hs⟩ := split_list l hcases
  rw [hsum] at hs
  -- a·(k+1) + b = (k+1)·h + k forces a ≤ h, and then a + b = k + h + k·(h − a) ≥ k + h
  have ha : a ≤ h := by
    by_contra hah
    push Not at hah
    have : (k + 1) * (h + 1) ≤ a * (k + 1) := by nlinarith
    nlinarith
  have hab : k + h ≤ a + b := by
    have : (a : ℤ) * (k + 1) + b = (k + 1) * h + k := by exact_mod_cast hs.symm
    have hb : (b : ℤ) = (k + 1) * (h - a) + k := by linarith
    have : (0 : ℤ) ≤ k * (h - a) := mul_nonneg (by positivity) (by omega)
    have : (k : ℤ) + h ≤ a + b := by nlinarith
    exact_mod_cast this
  omega

end Simplex

#print axioms Simplex.lower_bound_all_rows
#print axioms Simplex.sixtyfour_needs_eight
