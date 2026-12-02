import Proofs.Tetrahedral

/-!
# Every natural number is a sum of at most 16 tetrahedral numbers

Unconditional and complete. The idea extends the row-2 proof via the pairing identity
`tet (x + t) + tet (x − t) = 2·tet x + x·t²`:

* four pairs around a centre `c` give `8·tet c + c·A` for any `A ≤ c²`
  (Lagrange's four-square theorem writes `A = t₁² + t₂² + t₃² + t₄²`);
* using two neighbouring centres `x` and `x + 1` (which share no common factor) we can write
  `n − 8·tet x − 8·tet (x+1) = x·A + (x+1)·B` for every `n ≥ 4169` (16 terms);
* every `n < 4169` is checked by computer inside Lean (`decide`).
-/

namespace Tetrahedral

open Simplex

lemma SumOfAtMost.add {k r s m n : ℕ} (h₁ : SumOfAtMost k r m) (h₂ : SumOfAtMost k s n) :
    SumOfAtMost k (r + s) (m + n) := by
  obtain ⟨l₁, hl₁, e₁, s₁⟩ := h₁
  obtain ⟨l₂, hl₂, e₂, s₂⟩ := h₂
  refine ⟨l₁ ++ l₂, by simp; omega, ?_, by simp [s₁, s₂]⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact e₁ v hv
  · exact e₂ v hv

lemma SumOfAtMost.mono {k r s n : ℕ} (h : SumOfAtMost k r n) (hrs : r ≤ s) : SumOfAtMost k s n := by
  obtain ⟨l, hl, e, hs⟩ := h
  exact ⟨l, by omega, e, hs⟩

/-- **Four pairs.** For `A ≤ c²`, `8·tet c + c·A` is a sum of at most 8 tetrahedral numbers. -/
theorem four_pairs (c A : ℕ) (hA : A ≤ c ^ 2) : SumOfAtMost 3 8 (8 * tet c + c * A) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares A
  have hle : ∀ t, t ^ 2 ≤ A → t ≤ c := by
    intro t ht
    by_contra hc
    push Not at hc
    have : c ^ 2 < t ^ 2 := Nat.pow_lt_pow_left hc two_ne_zero
    omega
  have ha := hle a (by rw [← h]; nlinarith [sq_nonneg b, sq_nonneg d, sq_nonneg e])
  have hb := hle b (by rw [← h]; nlinarith [sq_nonneg a, sq_nonneg d, sq_nonneg e])
  have hd := hle d (by rw [← h]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg e])
  have he := hle e (by rw [← h]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
  have := sumOfAtMost_of_tets [c + a, c - a, c + b, c - b, c + d, c - d, c + e, c - e]
    (8 * tet c + c * A) ?_
  · simpa using this
  have pa : (tet (c + a) : ℤ) + tet (c - a) = 2 * tet c + c * a ^ 2 := by
    exact_mod_cast pair_identity c a ha
  have pb : (tet (c + b) : ℤ) + tet (c - b) = 2 * tet c + c * b ^ 2 := by
    exact_mod_cast pair_identity c b hb
  have pd : (tet (c + d) : ℤ) + tet (c - d) = 2 * tet c + c * d ^ 2 := by
    exact_mod_cast pair_identity c d hd
  have pe : (tet (c + e) : ℤ) + tet (c - e) = 2 * tet c + c * e ^ 2 := by
    exact_mod_cast pair_identity c e he
  have hA' : (a : ℤ) ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = A := by exact_mod_cast h
  have key : ((([c + a, c - a, c + b, c - b, c + d, c - d, c + e, c - e].map tet).sum : ℕ) : ℤ)
      = ((8 * tet c + c * A : ℕ) : ℤ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linear_combination pa + pb + pd + pe + (c : ℤ) * hA'
  exact_mod_cast key

/-- The part used by both centres: `F x = 8·tet x + 8·tet (x+1)`. -/
def F (x : ℕ) : ℕ := 8 * tet x + 8 * tet (x + 1)

lemma three_mul_F (x : ℕ) :
    3 * (F x : ℤ) = 4 * ((x : ℤ) ^ 3 - x) + 4 * (((x : ℤ) + 1) ^ 3 - (x + 1)) := by
  have h1 := six_mul_tet_int x
  have h2 := six_mul_tet_int (x + 1)
  unfold F
  push_cast at h2 ⊢
  linear_combination 4 * h1 + 4 * h2

/-- Consecutive centres overlap: `F (x+1) + (x+1)² ≤ F x + x³ + 1` for `x ≥ 11`. -/
lemma overlap (x : ℕ) (hx : 11 ≤ x) : F (x + 1) + (x + 1) ^ 2 ≤ F x + x ^ 3 + 1 := by
  have h1 := three_mul_F x
  have h2 := three_mul_F (x + 1)
  have hx' : (11 : ℤ) ≤ x := by exact_mod_cast hx
  have : (3 : ℤ) * (F (x + 1) + (x + 1) ^ 2) ≤ 3 * (F x + x ^ 3 + 1) := by
    push_cast at h2 ⊢
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x - 11) (sq_nonneg (x : ℤ)), sq_nonneg ((x : ℤ) - 11)]
  have : ((F (x + 1) + (x + 1) ^ 2 : ℕ) : ℤ) ≤ ((F x + x ^ 3 + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

lemma F_eleven : F 11 = 4048 := by decide

/-- **Large n.** Every `n ≥ 4169` is a sum of at most 16 tetrahedral numbers. -/
theorem sixteen_large (n : ℕ) (hn : 4169 ≤ n) : SumOfAtMost 3 16 n := by
  classical
  set P : ℕ → Prop := fun x => F x + x ^ 2 ≤ n with hP
  have hP11 : P 11 := by simp only [hP, F_eleven]; omega
  set x := Nat.findGreatest P n with hxdef
  have h11 : 11 ≤ x := Nat.le_findGreatest (by omega) hP11
  have hPx : P x := Nat.findGreatest_spec (m := 11) (by omega) hP11
  have hxn : x + 1 ≤ n := by
    have : x ^ 2 ≤ n := by simp only [hP] at hPx; omega
    nlinarith
  have hnot : ¬ P (x + 1) := Nat.findGreatest_is_greatest (by omega) hxn
  simp only [hP, not_le] at hnot hPx
  have hov := overlap x h11
  -- M = n − F x lies in [x², x³]
  set M := n - F x with hM
  have hM1 : x ^ 2 ≤ M := by omega
  have hM2 : M ≤ x ^ 3 := by omega
  have hx0 : 0 < x := by omega
  set q := M / x with hq
  set B := M % x with hB
  have hqB : x * q + B = M := Nat.div_add_mod M x
  have hBx : B < x := Nat.mod_lt M hx0
  have hqx : x ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hx0]
    nlinarith
  have hq2 : q ≤ x ^ 2 := by
    rw [hq]
    apply Nat.div_le_of_le_mul
    calc M ≤ x ^ 3 := hM2
      _ = x * x ^ 2 := by ring
  set A := q - B with hA
  have hqAB : q = A + B := by omega
  have hsplit : M = x * A + (x + 1) * B := by
    rw [← hqB, hqAB]
    ring
  have h1 := four_pairs x A (by omega)
  have h2 := four_pairs (x + 1) B (by nlinarith)
  have h12 := SumOfAtMost.add h1 h2
  have hn' : n = 8 * tet x + x * A + (8 * tet (x + 1) + (x + 1) * B) := by
    have : n = F x + M := by omega
    rw [this, hsplit]
    unfold F
    ring
  rw [hn']
  simpa using h12

/-- `allBelow f N` checks `f k = true` for every `k < N` (a loop the kernel evaluates easily). -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

lemma allBelow_spec (f : ℕ → Bool) (N : ℕ) (h : allBelow f N = true) : ∀ k < N, f k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 k hk
    · exact h.1

/-- Tetrahedral numbers up to 4960, largest first (for a fast greedy-first search). -/
def smallTets : List ℕ := (List.range 30).reverse.map (entry 3)

/-- **Small n**, checked by computer in Lean: every `n < 4169` is a sum of at most 16
tetrahedral numbers (the search finds the greedy decomposition, which never needs more than 8). -/
theorem sixteen_small (n : ℕ) (hn : n < 4169) : SumOfAtMost 3 16 n := by
  have hall : allBelow (go smallTets 16) 4169 = true := by decide +kernel
  have key := allBelow_spec _ _ hall n hn
  obtain ⟨l, hl, hmem, hsum⟩ := (go_iff smallTets 16 n).mp key
  refine ⟨l, hl, fun v hv => ?_, hsum⟩
  have := hmem v hv
  simp only [smallTets, List.mem_map, List.mem_reverse, List.mem_range] at this
  obtain ⟨i, -, rfl⟩ := this
  exact (isEntry_iff 3 _).mpr ⟨i, rfl⟩

/-- **Every natural number is a sum of at most 16 tetrahedral numbers.** -/
theorem sixteen (n : ℕ) : SumOfAtMost 3 16 n := by
  rcases Nat.lt_or_ge n 4169 with h | h
  · exact sixteen_small n h
  · exact sixteen_large n h

end Tetrahedral

#print axioms Tetrahedral.sixteen
