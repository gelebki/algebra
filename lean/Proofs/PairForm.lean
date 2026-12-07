import Proofs.Bands
import Proofs.Tetrahedral

/-!
# Seven indices as one singleton and three pairs: the ternary quadratic reduction

`Q(x) = (x³ − x)/6` (`Weyl.Q`). For a pair `(a, b)` put `D = a + b`, `d = a − b`.

* **`pair_identity`:** `24(Q a + Q b) = D³ − 4D + 3·D·d²`.
* **`pair_even`, `pair_odd`:** the parity-free forms `Q(m+e) + Q(m−e) = 2Q(m) + m·e²` and
  `2(Q(m+1+e) + Q(m−e)) = 2(Q(m+1) + Q(m)) + (2m+1)·e(e+1)`.
* **`seven_pairs_iff`:** for a singleton `x` and pair data `D, d : Fin 3 → ℤ`,
  `n = Q x + Σ (Q aₖ + Q bₖ)` with `aₖ + bₖ = Dₖ`, `aₖ − bₖ = dₖ` for some integers `a, b`
  **iff** `dₖ ≡ Dₖ (mod 2)` for every `k` and `24(n − Q x) − Σ (Dₖ³ − 4Dₖ) = 3 Σ Dₖ dₖ²`.
  No parity assumption links different pairs.
* **`pair_window`:** with `a + b = D`, `a − b = d`: `lo ≤ a, b ≤ hi ↔ |d| ≤ D − 2lo ∧ |d| ≤ 2hi − D`.
* **`sevens_of_pair_form`:** the right-hand side with `x ≥ 0` and `|dₖ| ≤ Dₖ` gives
  `Simplex.SumOfAtMost 3 7 n`.
* **`pair_form_card_le`** (the counting obstruction): for fixed `x` and `D`, at most `(r+1)³` values of `n`
  are represented with `|dₖ| ≤ 2r` and `dₖ ≡ Dₖ (mod 2)`.
-/

namespace Weyl

open Finset

/-- **The pair identity.** -/
lemma pair_identity (a b : ℤ) :
    24 * (Q a + Q b) = (a + b) ^ 3 - 4 * (a + b) + 3 * (a + b) * (a - b) ^ 2 := by
  have ha := six_Q a; have hb := six_Q b; linear_combination 4 * ha + 4 * hb

/-- Even pair sum `D = 2m`, `d = 2e`. -/
lemma pair_even (m e : ℤ) : Q (m + e) + Q (m - e) = 2 * Q m + m * e ^ 2 := by
  have h1 := six_Q (m + e); have h2 := six_Q (m - e); have h3 := six_Q m
  have : 6 * (Q (m + e) + Q (m - e)) = 6 * (2 * Q m + m * e ^ 2) := by linear_combination h1 + h2 - 2 * h3
  linarith

/-- Odd pair sum `D = 2m + 1`, `d = 2e + 1`: a triangular-number form. -/
lemma pair_odd (m e : ℤ) :
    2 * (Q (m + 1 + e) + Q (m - e)) = 2 * (Q (m + 1) + Q m) + (2 * m + 1) * (e * (e + 1)) := by
  have h1 := six_Q (m + 1 + e); have h2 := six_Q (m - e); have h3 := six_Q (m + 1); have h4 := six_Q m
  have : 6 * (2 * (Q (m + 1 + e) + Q (m - e))) = 6 * (2 * (Q (m + 1) + Q m) + (2 * m + 1) * (e * (e + 1))) := by
    linear_combination 2 * h1 + 2 * h2 - 2 * h3 - 2 * h4
  linarith

/-- **Equivalence, both directions.** -/
theorem seven_pairs_iff (n x : ℤ) (D d : Fin 3 → ℤ) :
    (∃ a b : Fin 3 → ℤ, (∀ k, a k + b k = D k ∧ a k - b k = d k) ∧ n = Q x + ∑ k, (Q (a k) + Q (b k))) ↔
      (∀ k, 2 ∣ D k - d k) ∧ 24 * (n - Q x) - ∑ k, (D k ^ 3 - 4 * D k) = 3 * ∑ k, D k * d k ^ 2 := by
  constructor
  · rintro ⟨a, b, hab, hn⟩
    refine ⟨fun k => ⟨b k, by have := hab k; omega⟩, ?_⟩
    have key : ∀ k, 24 * (Q (a k) + Q (b k)) = D k ^ 3 - 4 * D k + 3 * (D k * d k ^ 2) := by
      intro k; rw [pair_identity, (hab k).1, (hab k).2]; ring
    have hs : 24 * ∑ k, (Q (a k) + Q (b k)) = ∑ k, (D k ^ 3 - 4 * D k) + 3 * ∑ k, D k * d k ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => key k
    rw [hn]; linarith
  · rintro ⟨hpar, hid⟩
    choose c hc using hpar
    refine ⟨fun k => d k + c k, fun k => c k, fun k => ⟨by have := hc k; dsimp only; omega, by ring⟩, ?_⟩
    have key : ∀ k, 24 * (Q (d k + c k) + Q (c k)) = D k ^ 3 - 4 * D k + 3 * (D k * d k ^ 2) := by
      intro k; rw [pair_identity]
      have hD : D k = d k + c k + c k := by have := hc k; omega
      rw [hD]; ring
    have hs : 24 * ∑ k, (Q (d k + c k) + Q (c k)) = ∑ k, (D k ^ 3 - 4 * D k) + 3 * ∑ k, D k * d k ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => key k
    linarith

/-- **Window condition** for one pair. -/
lemma pair_window (a b D d lo hi : ℤ) (h1 : a + b = D) (h2 : a - b = d) :
    (lo ≤ a ∧ lo ≤ b ∧ a ≤ hi ∧ b ≤ hi) ↔ (|d| ≤ D - 2 * lo ∧ |d| ≤ 2 * hi - D) := by
  rw [abs_le, abs_le]; omega

lemma tet_eq_Q' (y : ℕ) : (Tetrahedral.tet y : ℤ) = Q y := by
  have h1 := Tetrahedral.six_mul_tet_int y
  have h2 := six_Q y
  omega

/-- **Back to Pollock.** The ternary condition with nonnegative indices gives seven tetrahedral numbers. -/
theorem sevens_of_pair_form (n x : ℕ) (D d : Fin 3 → ℤ) (hpar : ∀ k, 2 ∣ D k - d k)
    (hid : 24 * ((n : ℤ) - Q x) - ∑ k, (D k ^ 3 - 4 * D k) = 3 * ∑ k, D k * d k ^ 2)
    (hnn : ∀ k, |d k| ≤ D k) : Simplex.SumOfAtMost 3 7 n := by
  obtain ⟨a, b, hab, hn⟩ := (seven_pairs_iff n x D d).mpr ⟨hpar, hid⟩
  have ha : ∀ k, 0 ≤ a k ∧ 0 ≤ b k := by
    intro k
    have := (pair_window (a k) (b k) (D k) (d k) 0 (D k) (hab k).1 (hab k).2).mpr
      ⟨by simpa using hnn k, by linarith [hnn k]⟩
    exact ⟨this.1, this.2.1⟩
  have := Tetrahedral.sumOfAtMost_of_tets
    [x, (a 0).toNat, (b 0).toNat, (a 1).toNat, (b 1).toNat, (a 2).toNat, (b 2).toNat] n ?_
  · simpa using this
  have hz : ((([x, (a 0).toNat, (b 0).toNat, (a 1).toNat, (b 1).toNat, (a 2).toNat, (b 2).toNat].map
      Tetrahedral.tet).sum : ℕ) : ℤ) = n := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [tet_eq_Q', Int.toNat_of_nonneg (ha 0).1, Int.toNat_of_nonneg (ha 0).2,
      Int.toNat_of_nonneg (ha 1).1, Int.toNat_of_nonneg (ha 1).2,
      Int.toNat_of_nonneg (ha 2).1, Int.toNat_of_nonneg (ha 2).2]
    rw [hn, Fin.sum_univ_three]; ring
  exact_mod_cast hz

/-- `n` is represented by the pair form with data `x, D` and differences bounded by `2r`. -/
def PairRep (x : ℤ) (D : Fin 3 → ℤ) (r : ℕ) (n : ℤ) : Prop :=
  ∃ d : Fin 3 → ℤ, (∀ k, 2 ∣ D k - d k ∧ |d k| ≤ 2 * r) ∧
    24 * (n - Q x) - ∑ k, (D k ^ 3 - 4 * D k) = 3 * ∑ k, D k * d k ^ 2

/-- **Counting obstruction.** For fixed singleton `x` and pair sums `D`, any finite set of represented
targets has at most `(r+1)³` elements: `n` depends only on `(|d₁|, |d₂|, |d₃|)`, and with the parity of
`dₖ` fixed by `Dₖ`, `|dₖ|` is determined by `⌊|dₖ|/2⌋ ∈ [0, r]`. -/
theorem pair_form_card_le (x : ℤ) (D : Fin 3 → ℤ) (r : ℕ) (s : Finset ℤ)
    (hs : ∀ n ∈ s, PairRep x D r n) : s.card ≤ (r + 1) ^ 3 := by
  classical
  let f : ℤ → (Fin 3 → ℤ) := fun n =>
    if h : PairRep x D r n then fun k => |Classical.choose h k| / 2 else 0
  have hmaps : ∀ n ∈ s, f n ∈ Fintype.piFinset (fun _ : Fin 3 => Icc (0 : ℤ) r) := by
    intro n hn
    have h := hs n hn
    simp only [f, h, ↓reduceDIte, Fintype.mem_piFinset, mem_Icc]
    intro k
    have hb := ((Classical.choose_spec h).1 k).2
    have := abs_nonneg (Classical.choose h k)
    constructor <;> omega
  have hinj : Set.InjOn f s := by
    intro n hn m hm hfe
    have h1 := hs n hn; have h2 := hs m hm
    simp only [f, h1, h2, ↓reduceDIte] at hfe
    set d := Classical.choose h1 with hd
    set e := Classical.choose h2 with he
    have sd := Classical.choose_spec h1; have se := Classical.choose_spec h2
    rw [← hd] at sd; rw [← he] at se
    have hsq : ∀ k, d k ^ 2 = e k ^ 2 := by
      intro k
      have hk := congrFun hfe k
      have p1 := (sd.1 k).1; have p2 := (se.1 k).1
      have habs : |d k| = |e k| := by
        rcases abs_choice (d k) with ha | ha <;> rcases abs_choice (e k) with hb | hb <;>
          rw [ha, hb] at hk ⊢ <;> omega
      rw [← sq_abs, habs, sq_abs]
    have hsum : ∑ k, D k * d k ^ 2 = ∑ k, D k * e k ^ 2 := sum_congr rfl fun k _ => by rw [hsq k]
    have := sd.2; have := se.2
    linarith
  calc s.card ≤ (Fintype.piFinset (fun _ : Fin 3 => Icc (0 : ℤ) r)).card :=
        card_le_card_of_injOn f hmaps hinj
    _ = (r + 1) ^ 3 := by
        rw [Fintype.card_piFinset]; simp [Int.card_Icc]

end Weyl
