import Proofs.Uniform.DyadicSelect
import Proofs.Uniform.SixWitness
import Proofs.Uniform.FormG

/-!
# A kernel-checked uniform density in every dyadic band

For `g = 4D`, `D = 2^j` (`j ≥ 1`), the five families
`n = tet(2t) + 6·tet(H) + H·m`,  `t < D`,  `H = hD`,  `m ∈ [8a, 8b)`,  `m mod 8 ∈ {1,2,3,5,6}`
with `(h, a, b) = (12, 16D², 18D²), (14, 8D², 12D²), (16, 0, 32D²), (20, 2D², 50D²), (24, 12D², 60D²)`
consist of distinct integers (dyadic selector: `n mod D` determines `t`), lie in disjoint subintervals of
`[50g³, 400g³) = [3200D³, 25600D³)`, and are sums of at most seven tetrahedral numbers
(`six_of_divisor` with `m ≤ H²` plus the seventh term `tet(2t)`).  Total: `5·D·134·D² = 670 D³`, i.e. a fraction
`670/22400 = 67/2240 ≈ 2.99%` of the band, for every `j ≥ 1`.
-/

namespace Tetrahedral

open Simplex

def P8 (m : ℕ) : Prop := m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6

instance : DecidablePred P8 := fun m => by unfold P8; infer_instance

lemma block5 (b : ℕ) : ((Finset.Ico (8 * b) (8 * b + 8)).filter P8).card = 5 := by
  have : (Finset.Ico (8 * b) (8 * b + 8)).filter P8 = ({1, 2, 3, 5, 6} : Finset ℕ).image (· + 8 * b) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, P8]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨x - 8 * b, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [this, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; rfl

lemma blocks_card (a c : ℕ) : ((Finset.Ico (8 * a) (8 * (a + c))).filter P8).card = 5 * c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hs : Finset.Ico (8 * a) (8 * (a + (c + 1))) =
        Finset.Ico (8 * a) (8 * (a + c)) ∪ Finset.Ico (8 * (a + c)) (8 * (a + c) + 8) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1
    rw [hs, Finset.filter_union, Finset.card_union_of_disjoint, ih, block5]
    · ring
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

/-- The family attached to one scale. -/
def fam (D H a b : ℕ) : Finset ℕ :=
  ((Finset.range D) ×ˢ ((Finset.Ico (8 * a) (8 * b)).filter P8)).image
    (fun p => tet (2 * p.1) + 6 * tet H + H * p.2)

lemma fam_card (j h a b : ℕ) (hh : 0 < h) (hab : a ≤ b) :
    (fam (2 ^ j) (h * 2 ^ j) a b).card = 2 ^ j * (5 * (b - a)) := by
  unfold fam
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  · have := blocks_card a (b - a); rw [show a + (b - a) = b by omega] at this; rw [this]
  · rintro ⟨t, m⟩ ht ⟨t', m'⟩ ht' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at ht ht'
    simp only at he
    obtain ⟨c1, hc1⟩ : 2 ^ j ∣ 6 * tet (h * 2 ^ j) := by
      rw [six_mul_tet (h * 2 ^ j)]
      exact ⟨(h * 2 ^ j + 1) * h * (h * 2 ^ j - 1), by ring⟩
    have he' : tet (2 * t) + 2 ^ j * (c1 + h * m) = tet (2 * t') + 2 ^ j * (c1 + h * m') := by
      rw [← hc1] at *; nlinarith [he]
    have hmod : tet (2 * t) % 2 ^ j = tet (2 * t') % 2 ^ j := by
      have := congrArg (· % 2 ^ j) he'
      simpa [Nat.add_mul_mod_self_left] using this
    have htt := tet_two_mod_inj j t t' hmod
    rw [Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt ht'.1] at htt
    subst htt
    have : h * 2 ^ j * m = h * 2 ^ j * m' := by omega
    have hpos : 0 < h * 2 ^ j := by positivity
    have := Nat.eq_of_mul_eq_mul_left hpos this
    simp [this]

lemma notExc_of_P8 (m : ℕ) (h : P8 m) : NotExc m :=
  notExc_of_mod8_G m (by unfold P8 at h; omega)

/-- Every member of a family is a sum of at most seven tetrahedral numbers. -/
lemma fam_seven (D H a b : ℕ) (hb : 8 * b ≤ H ^ 2) :
    ∀ n ∈ fam D H a b, SumOfAtMost 3 7 n := by
  intro n hn
  simp only [fam, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Ico] at hn
  obtain ⟨⟨t, m⟩, ⟨_, ⟨_, hm⟩, hP⟩, rfl⟩ := hn
  have h6 := six_of_divisor (6 * tet H + H * m) H m (by omega) (notExc_of_P8 m hP) rfl
  have := seven_of_six_add _ (2 * t) h6
  rwa [show tet (2 * t) + (6 * tet H + H * m) = tet (2 * t) + 6 * tet H + H * m by ring] at this

/-- Every member lies in `[H³ − H + 8aH, (4D³ + 3(H³ − H + 8bH))/3)`. -/
lemma fam_range (D H a b : ℕ) :
    ∀ n ∈ fam D H a b, (H : ℤ) ^ 3 - H + H * (8 * a) ≤ n ∧
      3 * (n : ℤ) < 4 * (D : ℤ) ^ 3 + 3 * ((H : ℤ) ^ 3 - H + H * (8 * b)) := by
  intro n hn
  simp only [fam, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Ico] at hn
  obtain ⟨⟨t, m⟩, ⟨ht, ⟨hm1, hm2⟩, _⟩, rfl⟩ := hn
  have h6 := six_mul_tet_int H
  have hl := tet_two_lt t D ht
  have hlz : (3 * tet (2 * t) : ℤ) < 4 * (D : ℤ) ^ 3 := by exact_mod_cast hl
  have hm1z : ((8 * a : ℕ) : ℤ) ≤ m := by exact_mod_cast hm1
  have hm2z : (m : ℤ) < ((8 * b : ℕ) : ℤ) := by exact_mod_cast hm2
  have hH : (0 : ℤ) ≤ H := by positivity
  push_cast at hm1z hm2z ⊢
  constructor
  · nlinarith [Nat.zero_le (tet (2 * t))]
  · nlinarith

lemma disjoint_of_bounds (s s' : Finset ℕ) (A B : ℤ)
    (h1 : ∀ n ∈ s, 3 * (n : ℤ) < A) (h2 : ∀ n ∈ s', B ≤ (n : ℤ)) (hAB : A ≤ 3 * B) : Disjoint s s' := by
  rw [Finset.disjoint_left]; intro n hn hn'; have := h1 n hn; have := h2 n hn'; omega

/-- Range of one family in closed polynomial form (`H = hD`, `a = αD²`, `b = βD²`). -/
lemma fam_poly (D h α β : ℕ) :
    ∀ n ∈ fam D (h * D) (α * D ^ 2) (β * D ^ 2),
      ((h : ℤ) ^ 3 + 8 * h * α) * (D : ℤ) ^ 3 - h * D ≤ n ∧
      3 * (n : ℤ) < (4 + 3 * ((h : ℤ) ^ 3 + 8 * h * β)) * (D : ℤ) ^ 3 - 3 * h * D := by
  intro n hn
  obtain ⟨h1, h2⟩ := fam_range D (h * D) (α * D ^ 2) (β * D ^ 2) n hn
  push_cast at h1 h2
  constructor <;> nlinarith

open Classical in
/-- **Uniform band density (kernel-checked).**  For every `j ≥ 1`, with `D = 2^j` and `g = 4D`, at least
`670 D³ = (67/2240)·(350 g³)` of the `350 g³ = 22400 D³` integers in `[50g³, 400g³)` are sums of at most seven
tetrahedral numbers. -/
theorem band_density (j : ℕ) (hj : 1 ≤ j) :
    670 * (2 ^ j) ^ 3 ≤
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
  set F1 := fam D (12 * D) (16 * D ^ 2) (18 * D ^ 2)
  set F2 := fam D (14 * D) (8 * D ^ 2) (12 * D ^ 2)
  set F3 := fam D (16 * D) (0 * D ^ 2) (32 * D ^ 2)
  set F4 := fam D (20 * D) (2 * D ^ 2) (50 * D ^ 2)
  set F5 := fam D (24 * D) (12 * D ^ 2) (60 * D ^ 2)
  have p1 := fam_poly D 12 16 18; have p2 := fam_poly D 14 8 12; have p3 := fam_poly D 16 0 32
  have p4 := fam_poly D 20 2 50; have p5 := fam_poly D 24 12 60
  push_cast at p1 p2 p3 p4 p5
  -- every family member lies in the band and is a sum of seven
  have seven : ∀ (h α β : ℕ), 8 * (β * D ^ 2) ≤ (h * D) ^ 2 →
      fam D (h * D) (α * D ^ 2) (β * D ^ 2) ⊆ ((Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter
        (fun n => SumOfAtMost 3 7 n)) ∨ True := fun _ _ _ _ => Or.inr trivial
  have sub : ∀ F : Finset ℕ, (∀ n ∈ F, SumOfAtMost 3 7 n) → (∀ n ∈ F, (3200 * D ^ 3 : ℤ) ≤ n) →
      (∀ n ∈ F, 3 * (n : ℤ) < 3 * (25600 * D ^ 3)) →
      F ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro F hs hl hu n hn
    have a1 := hl n hn; have a2 := hu n hn
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by exact_mod_cast a1, ?_⟩, hs n hn⟩
    have : (n : ℤ) < 25600 * D ^ 3 := by omega
    exact_mod_cast this
  have s1 := fam_seven D (12 * D) (16 * D ^ 2) (18 * D ^ 2) (by nlinarith)
  have s2 := fam_seven D (14 * D) (8 * D ^ 2) (12 * D ^ 2) (by nlinarith)
  have s3 := fam_seven D (16 * D) (0 * D ^ 2) (32 * D ^ 2) (by nlinarith)
  have s4 := fam_seven D (20 * D) (2 * D ^ 2) (50 * D ^ 2) (by nlinarith)
  have s5 := fam_seven D (24 * D) (12 * D ^ 2) (60 * D ^ 2) (by nlinarith)
  have U : F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter
      (fun n => SumOfAtMost 3 7 n) := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_) ?_
    · exact sub _ s1 (fun n hn => by have := (p1 n hn).1; nlinarith) (fun n hn => by have := (p1 n hn).2; nlinarith)
    · exact sub _ s2 (fun n hn => by have := (p2 n hn).1; nlinarith) (fun n hn => by have := (p2 n hn).2; nlinarith)
    · exact sub _ s3 (fun n hn => by have := (p3 n hn).1; nlinarith) (fun n hn => by have := (p3 n hn).2; nlinarith)
    · exact sub _ s4 (fun n hn => by have := (p4 n hn).1; nlinarith) (fun n hn => by have := (p4 n hn).2; nlinarith)
    · exact sub _ s5 (fun n hn => by have := (p5 n hn).1; nlinarith) (fun n hn => by have := (p5 n hn).2; nlinarith)
  -- disjointness, sequentially
  have d2 : Disjoint F1 F2 := disjoint_of_bounds _ _ (10372 * (D : ℤ) ^ 3 - 36 * D) (3640 * (D : ℤ) ^ 3 - 14 * D)
    (fun n hn => by have := (p1 n hn).2; nlinarith) (fun n hn => by have := (p2 n hn).1; nlinarith) (by nlinarith)
  have d3 : Disjoint (F1 ∪ F2) F3 := disjoint_of_bounds _ _ (12268 * (D : ℤ) ^ 3 - 42 * D) (4096 * (D : ℤ) ^ 3 - 16 * D)
    (fun n hn => by
      rcases Finset.mem_union.mp hn with hn | hn
      · have := (p1 n hn).2; nlinarith
      · have := (p2 n hn).2; nlinarith)
    (fun n hn => by have := (p3 n hn).1; nlinarith) (by nlinarith)
  have d4 : Disjoint (F1 ∪ F2 ∪ F3) F4 := disjoint_of_bounds _ _ (24580 * (D : ℤ) ^ 3 - 48 * D) (8320 * (D : ℤ) ^ 3 - 20 * D)
    (fun n hn => by
      rcases Finset.mem_union.mp hn with hn | hn
      · rcases Finset.mem_union.mp hn with hn | hn
        · have := (p1 n hn).2; nlinarith
        · have := (p2 n hn).2; nlinarith
      · have := (p3 n hn).2; nlinarith)
    (fun n hn => by have := (p4 n hn).1; nlinarith) (by nlinarith)
  have d5 : Disjoint (F1 ∪ F2 ∪ F3 ∪ F4) F5 := disjoint_of_bounds _ _ (48004 * (D : ℤ) ^ 3 - 60 * D) (16128 * (D : ℤ) ^ 3 - 24 * D)
    (fun n hn => by
      rcases Finset.mem_union.mp hn with hn | hn
      · rcases Finset.mem_union.mp hn with hn | hn
        · rcases Finset.mem_union.mp hn with hn | hn
          · have := (p1 n hn).2; nlinarith
          · have := (p2 n hn).2; nlinarith
        · have := (p3 n hn).2; nlinarith
      · have := (p4 n hn).2; nlinarith)
    (fun n hn => by have := (p5 n hn).1; nlinarith) (by nlinarith)
  have hc := Finset.card_le_card U
  rw [Finset.card_union_of_disjoint d5, Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
    Finset.card_union_of_disjoint d2] at hc
  have c1 := fam_card j 12 (16 * D ^ 2) (18 * D ^ 2) (by norm_num) (by nlinarith)
  have c2 := fam_card j 14 (8 * D ^ 2) (12 * D ^ 2) (by norm_num) (by nlinarith)
  have c3 := fam_card j 16 (0 * D ^ 2) (32 * D ^ 2) (by norm_num) (by nlinarith)
  have c4 := fam_card j 20 (2 * D ^ 2) (50 * D ^ 2) (by norm_num) (by nlinarith)
  have c5 := fam_card j 24 (12 * D ^ 2) (60 * D ^ 2) (by norm_num) (by nlinarith)
  rw [← hDdef] at c1 c2 c3 c4 c5
  rw [c1, c2, c3, c4, c5] at hc
  have e1 : 18 * D ^ 2 - 16 * D ^ 2 = 2 * D ^ 2 := by rw [← Nat.sub_mul]
  have e2 : 12 * D ^ 2 - 8 * D ^ 2 = 4 * D ^ 2 := by rw [← Nat.sub_mul]
  have e3 : 32 * D ^ 2 - 0 * D ^ 2 = 32 * D ^ 2 := by simp
  have e4 : 50 * D ^ 2 - 2 * D ^ 2 = 48 * D ^ 2 := by rw [← Nat.sub_mul]
  have e5 : 60 * D ^ 2 - 12 * D ^ 2 = 48 * D ^ 2 := by rw [← Nat.sub_mul]
  rw [e1, e2, e3, e4, e5] at hc
  nlinarith [hc]

end Tetrahedral
