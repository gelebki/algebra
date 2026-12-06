import Proofs.Uniform.BandCount2

/-!
# Band density 2/7: every non-exceptional `m`

`excB m` decides whether `m = 4^e(8l+7)`.  With `cnt L = #{m < L : excB m}`:
`cnt (4L) = cnt L + ⌊L/2⌋` (exceptional multiples of 4, plus `m ≡ 7 mod 8`), hence
`6·cnt(4^r) + 4 = 4^r` and `6·cnt(7·4^r) + 10 = 7·4^r` for `r ≥ 1`.
Families A (`E = H = 16D`, `m < 256D² = 4^(j+4)`) and B (`E = 8D`, `H = 24D`, `m < 448D² = 7·4^(j+3)`)
then give at least `6400 D³ = (2/7)·22400 D³` distinct integers of the band.
-/

namespace Tetrahedral

open Simplex

def excB (m : ℕ) : Bool :=
  if h : m = 0 then false else if m % 4 = 0 then excB (m / 4) else decide (m % 8 = 7)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)

lemma excB_zero : excB 0 = false := by rw [excB]; simp

lemma excB_four_mul (m : ℕ) : excB (4 * m) = excB m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [excB_zero]
  · rw [excB]; simp only [show 4 * m ≠ 0 by omega, dite_false, show 4 * m % 4 = 0 by omega, if_true]
    rw [show 4 * m / 4 = m by omega]

lemma excB_not_four (m : ℕ) (h : m % 4 ≠ 0) : excB m = decide (m % 8 = 7) := by
  rw [excB]; simp only [show m ≠ 0 by omega, dite_false, h, if_false]

lemma excB_of_exc (e l : ℕ) : excB (4 ^ e * (8 * l + 7)) = true := by
  induction e with
  | zero => simp only [pow_zero, one_mul]; rw [excB_not_four _ (by omega)]; simp
  | succ e ih => rw [pow_succ, mul_comm (4 ^ e) 4, mul_assoc, excB_four_mul]; exact ih

lemma notExc_of_excB (m : ℕ) (h : excB m = false) : NotExc m := by
  intro e l he; rw [he, excB_of_exc] at h; exact Bool.noConfusion h

def cntE (L : ℕ) : ℕ := ((Finset.range L).filter (fun m => excB m = true)).card

lemma cnt7mod8 (L : ℕ) : ((Finset.range (4 * L)).filter (fun m => m % 8 = 7)).card = L / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Finset.range (4 * (L + 1)) = Finset.range (4 * L) ∪ Finset.Ico (4 * L) (4 * L + 4) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1
    rw [hs, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (by rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih]
    rcases Nat.even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (Finset.Ico (4 * L) (4 * L + 4)).filter (fun m => m % 8 = 7) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x hx; simp only [Finset.mem_Ico] at hx; omega
      rw [this]; simp; omega
    · have : (Finset.Ico (4 * L) (4 * L + 4)).filter (fun m => m % 8 = 7) = {4 * L + 3} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [this]; simp; omega

lemma cntE_four (L : ℕ) : cntE (4 * L) = cntE L + L / 2 := by
  unfold cntE
  rw [← Finset.card_filter_add_card_filter_not (p := fun m => m % 4 = 0)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  · have : (Finset.range (4 * L)).filter (fun m => excB m = true ∧ m % 4 = 0) =
        ((Finset.range L).filter (fun m => excB m = true)).image (4 * ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, he, h4⟩
        refine ⟨x / 4, ⟨by omega, ?_⟩, by omega⟩
        rw [← excB_four_mul, show 4 * (x / 4) = x by omega]; exact he
      · rintro ⟨y, ⟨hy, he⟩, rfl⟩; exact ⟨by omega, by rw [excB_four_mul]; exact he, by omega⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  · rw [← cnt7mod8 L]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, he, h4⟩; rw [excB_not_four _ h4] at he; exact ⟨hx, by simpa using he⟩
    · rintro ⟨hx, h7⟩; exact ⟨hx, by rw [excB_not_four _ (by omega)]; simpa using h7, by omega⟩

lemma excB_small (m : ℕ) (hm : m < 7) : excB m = false := by
  have h1 : excB 1 = false := by rw [excB_not_four _ (by norm_num)]; decide
  interval_cases m
  · exact excB_zero
  · exact h1
  · rw [excB_not_four _ (by norm_num)]; decide
  · rw [excB_not_four _ (by norm_num)]; decide
  · calc excB 4 = excB (4 * 1) := rfl
      _ = excB 1 := excB_four_mul 1
      _ = false := h1
  · rw [excB_not_four _ (by norm_num)]; decide
  · rw [excB_not_four _ (by norm_num)]; decide

lemma cntE_seven_base : cntE 7 = 0 := by
  unfold cntE; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx; rw [Finset.mem_range] at hx; rw [excB_small x hx]; simp

lemma cntE_one : cntE 1 = 0 := by
  unfold cntE; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx; rw [Finset.mem_range] at hx; rw [excB_small x (by omega)]; simp

lemma cntE_pow4 (r : ℕ) : 6 * cntE (4 ^ (r + 1)) + 4 = 4 ^ (r + 1) := by
  induction r with
  | zero => rw [show 4 ^ (0 + 1) = 4 * 1 by norm_num, cntE_four, cntE_one]
  | succ r ih =>
    rw [show 4 ^ (r + 1 + 1) = 4 * 4 ^ (r + 1) by ring, cntE_four]
    have h2 : 4 ^ (r + 1) = 2 * (2 * 4 ^ r) := by ring
    rw [h2] at ih ⊢; rw [Nat.mul_div_cancel_left _ (by norm_num)]; omega

lemma cntE_seven (r : ℕ) : 6 * cntE (7 * 4 ^ (r + 1)) + 10 = 7 * 4 ^ (r + 1) := by
  induction r with
  | zero => rw [show 7 * 4 ^ (0 + 1) = 4 * 7 by norm_num, cntE_four, cntE_seven_base]
  | succ r ih =>
    rw [show 7 * 4 ^ (r + 1 + 1) = 4 * (7 * 4 ^ (r + 1)) by ring, cntE_four]
    have h2 : 7 * 4 ^ (r + 1) = 2 * (14 * 4 ^ r) := by ring
    rw [h2] at ih ⊢; rw [Nat.mul_div_cancel_left _ (by norm_num)]; omega

/-- Family with every non-exceptional `m < L`. -/
def fam3 (E H L : ℕ) : Finset ℕ :=
  ((Finset.range E) ×ˢ ((Finset.range L).filter (fun m => excB m = false))).image
    (fun p => tet (2 * p.1) + 6 * tet H + H * p.2)

lemma good_card (L : ℕ) : ((Finset.range L).filter (fun m => excB m = false)).card + cntE L = L := by
  unfold cntE
  have := Finset.card_filter_add_card_filter_not (s := Finset.range L) (p := fun m => excB m = false)
  simp only [Bool.not_eq_false, Finset.card_range] at this
  exact this

lemma fam3_card (e h L : ℕ) (hh : 0 < h) :
    (fam3 (2 ^ e) (h * 2 ^ e) L).card = 2 ^ e * (L - cntE L) := by
  unfold fam3
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  · have := good_card L; congr 1; omega
  · rintro ⟨t, m⟩ ht ⟨t', m'⟩ ht' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at ht ht'
    simp only at he
    obtain ⟨c1, hc1⟩ : 2 ^ e ∣ 6 * tet (h * 2 ^ e) := by
      rw [six_mul_tet (h * 2 ^ e)]; exact ⟨(h * 2 ^ e + 1) * h * (h * 2 ^ e - 1), by ring⟩
    have he' : tet (2 * t) + 2 ^ e * (c1 + h * m) = tet (2 * t') + 2 ^ e * (c1 + h * m') := by
      rw [← hc1] at *; nlinarith [he]
    have hmod : tet (2 * t) % 2 ^ e = tet (2 * t') % 2 ^ e := by
      have := congrArg (· % 2 ^ e) he'; simpa [Nat.add_mul_mod_self_left] using this
    have htt := tet_two_mod_inj e t t' hmod
    rw [Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt ht'.1] at htt
    subst htt
    have : h * 2 ^ e * m = h * 2 ^ e * m' := by omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h * 2 ^ e) this
    simp [this]

lemma fam3_seven (E H L : ℕ) (hL : L ≤ H ^ 2) : ∀ n ∈ fam3 E H L, SumOfAtMost 3 7 n := by
  intro n hn
  simp only [fam3, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hn
  obtain ⟨⟨t, m⟩, ⟨_, hm, hP⟩, rfl⟩ := hn
  have h6 := six_of_divisor (6 * tet H + H * m) H m (by omega) (notExc_of_excB m hP) rfl
  have := seven_of_six_add _ (2 * t) h6
  rwa [show tet (2 * t) + (6 * tet H + H * m) = tet (2 * t) + 6 * tet H + H * m by ring] at this

lemma fam3_range (E H L : ℕ) :
    ∀ n ∈ fam3 E H L, (H : ℤ) ^ 3 - H ≤ n ∧ 3 * (n : ℤ) < 4 * (E : ℤ) ^ 3 + 3 * ((H : ℤ) ^ 3 - H + H * L) := by
  intro n hn
  simp only [fam3, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hn
  obtain ⟨⟨t, m⟩, ⟨ht, hm, _⟩, rfl⟩ := hn
  have h6 := six_mul_tet_int H
  have hlz : (3 * tet (2 * t) : ℤ) < 4 * (E : ℤ) ^ 3 := by exact_mod_cast tet_two_lt t E ht
  have hm2z : (m : ℤ) < L := by exact_mod_cast hm
  have hH : (0 : ℤ) ≤ H := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  push_cast
  constructor
  · nlinarith [Nat.zero_le (tet (2 * t))]
  · nlinarith

open Classical in
/-- **Uniform band density 2/7 (kernel-checked).**  For every `j ≥ 1`, with `D = 2^j`, `g = 4D`: at least
`6400 D³ = (2/7)·350 g³` of the integers in `[50g³, 400g³)` are sums of at most seven tetrahedral numbers. -/
theorem band_density3 (j : ℕ) (hj : 1 ≤ j) :
    6400 * (2 ^ j) ^ 3 ≤
      ((Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  set D := 2 ^ j with hDdef
  have hD2 : 2 ≤ D := by
    rw [hDdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hDz : (2 : ℤ) ≤ D := by exact_mod_cast hD2
  have hD2' : (1 : ℤ) ≤ (D : ℤ) ^ 2 := by nlinarith
  have hD3 : (D : ℤ) ≤ (D : ℤ) ^ 3 := by
    have : (D : ℤ) ^ 3 = (D : ℤ) * (D : ℤ) ^ 2 := by ring
    rw [this]; nlinarith
  have eA : 2 ^ (j + 4) = 16 * D := by rw [hDdef, pow_add]; ring
  have eB : 2 ^ (j + 3) = 8 * D := by rw [hDdef, pow_add]; ring
  have LA : 4 ^ (j + 3 + 1) = 256 * D ^ 2 := by
    rw [hDdef, show j + 3 + 1 = j + 4 by ring, pow_add, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
      ← pow_mul]; ring_nf
  have LB : 7 * 4 ^ (j + 2 + 1) = 448 * D ^ 2 := by
    rw [hDdef, show j + 2 + 1 = j + 3 by ring, pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    ring_nf
  set FA := fam3 (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) (256 * D ^ 2)
  set FB := fam3 (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (448 * D ^ 2)
  have cA := fam3_card (j + 4) 1 (256 * D ^ 2) (by norm_num)
  have cB := fam3_card (j + 3) 3 (448 * D ^ 2) (by norm_num)
  have kA := cntE_pow4 (j + 3); rw [LA] at kA
  have kB := cntE_seven (j + 2); rw [LB] at kB
  have sA := fam3_seven (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) (256 * D ^ 2) (by rw [eA]; nlinarith)
  have sB := fam3_seven (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (448 * D ^ 2) (by rw [eB]; nlinarith)
  have rA := fam3_range (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) (256 * D ^ 2)
  have rB := fam3_range (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (448 * D ^ 2)
  have hEA : (2 : ℤ) ^ (j + 4) = 16 * (D : ℤ) := by exact_mod_cast eA
  have hEB : (2 : ℤ) ^ (j + 3) = 8 * (D : ℤ) := by exact_mod_cast eB
  push_cast at rA rB
  simp only [hEA, hEB] at rA rB
  have sub : ∀ F : Finset ℕ, (∀ n ∈ F, SumOfAtMost 3 7 n) → (∀ n ∈ F, (3200 * D ^ 3 : ℤ) ≤ n) →
      (∀ n ∈ F, 3 * (n : ℤ) < 3 * (25600 * D ^ 3)) →
      F ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro F hs hl hu n hn
    have a1 := hl n hn; have a2 := hu n hn
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by exact_mod_cast a1, ?_⟩, hs n hn⟩
    have : (n : ℤ) < 25600 * D ^ 3 := by omega
    exact_mod_cast this
  have U : FA ∪ FB ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    refine Finset.union_subset ?_ ?_
    · exact sub _ sA (fun n hn => by have := (rA n hn).1; nlinarith) (fun n hn => by have := (rA n hn).2; nlinarith)
    · exact sub _ sB (fun n hn => by have := (rB n hn).1; nlinarith) (fun n hn => by have := (rB n hn).2; nlinarith)
  have dAB : Disjoint FA FB := disjoint_of_bounds _ _ (40960 * (D : ℤ) ^ 3) (13824 * (D : ℤ) ^ 3 - 24 * D)
    (fun n hn => by have := (rA n hn).2; nlinarith) (fun n hn => by have := (rB n hn).1; nlinarith) (by nlinarith)
  have hc := Finset.card_le_card U
  rw [Finset.card_union_of_disjoint dAB, cA, cB, eA, eB] at hc
  -- 6·cnt + 4 = L  ⇒  L − cnt ≥ 5L/6
  have hA' : 6 * (256 * D ^ 2 - cntE (256 * D ^ 2)) ≥ 5 * (256 * D ^ 2) := by omega
  have hB' : 6 * (448 * D ^ 2 - cntE (448 * D ^ 2)) ≥ 5 * (448 * D ^ 2) := by omega
  generalize 256 * D ^ 2 - cntE (256 * D ^ 2) = a at hA' hc
  generalize 448 * D ^ 2 - cntE (448 * D ^ 2) = b at hB' hc
  nlinarith

end Tetrahedral
