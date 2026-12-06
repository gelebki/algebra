import Proofs.Uniform.BandCount4

/-!
# Generic block families for band packing

* `cntE_block`: in every aligned block `[cQ, (c+1)Q)`, `Q = 4^(r+1)`, at most `(Q + 8)/6` exceptional `m`;
  hence `good_Ico`: `6·#{m ∈ [aQ, bQ) : m non-exceptional} ≥ 5(b−a)Q − 8(b−a)`.
* `blk H xa xb lo hi`: `{tet(2x) + 6tet(H) + Hm : xa ≤ x < xb, lo ≤ m < hi, m non-exceptional}`.
* `blk_card`: for `E = 2^e ∣ H` and `[xa, xb) ⊆ [qE, (q+1)E)`, the map is injective.
* `blk_disj`: blocks with the same `H` whose `x`-ranges lie in `[0, E)` and are disjoint are disjoint.
* `blk_lift_disj`: for `H = E`, a block with `x ∈ [E, 2E)` is disjoint from one with `x ∈ [0, E)`, `m < H²`
  (superadditivity `tet(a+b) ≥ tet a + tet b`).
-/

namespace Tetrahedral

open Simplex

lemma cntE_succ_le (c : ℕ) : cntE (c + 1) ≤ cntE c + 1 := by
  unfold cntE
  calc ((Finset.range (c + 1)).filter (fun m => excB m = true)).card
      ≤ (insert c ((Finset.range c).filter (fun m => excB m = true))).card := by
        apply Finset.card_le_card; intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hx ⊢
        by_cases hxc : x = c
        · exact Or.inl hxc
        · exact Or.inr ⟨by omega, hx.2⟩
    _ ≤ _ := Finset.card_insert_le _ _

lemma cntE_mono {a b : ℕ} (h : a ≤ b) : cntE a ≤ cntE b := by
  unfold cntE; apply Finset.card_le_card; apply Finset.filter_subset_filter
  intro x hx; simp only [Finset.mem_range] at hx ⊢; omega

lemma cntE_mul_pow (c r : ℕ) : 6 * cntE (c * 4 ^ (r + 1)) + 4 * c = 6 * cntE c + 6 * (c / 2) + c * 4 ^ (r + 1) := by
  induction r with
  | zero => rw [show c * 4 ^ (0 + 1) = 4 * c by ring, cntE_four]; omega
  | succ r ih =>
    rw [show c * 4 ^ (r + 1 + 1) = 4 * (c * 4 ^ (r + 1)) by ring, cntE_four]
    have hd : c * 4 ^ (r + 1) / 2 = 2 * (c * 4 ^ r) := by
      rw [show c * 4 ^ (r + 1) = 2 * (2 * (c * 4 ^ r)) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hd]
    rw [show c * 4 ^ (r + 1) = 4 * (c * 4 ^ r) by ring] at ih ⊢
    generalize c * 4 ^ r = W at ih ⊢
    omega

/-- Exceptional count in an aligned block. -/
lemma cntE_block (c r : ℕ) : 6 * (cntE ((c + 1) * 4 ^ (r + 1)) - cntE (c * 4 ^ (r + 1))) ≤ 4 ^ (r + 1) + 8 := by
  have h1 := cntE_mul_pow (c + 1) r
  have h0 := cntE_mul_pow c r
  have hs := cntE_succ_le c
  have hd : (c + 1) / 2 ≤ c / 2 + 1 := by omega
  rw [show (c + 1) * 4 ^ (r + 1) = c * 4 ^ (r + 1) + 4 ^ (r + 1) by ring] at h1 ⊢
  generalize c * 4 ^ (r + 1) = W at h1 h0 ⊢
  generalize 4 ^ (r + 1) = Q at h1 ⊢
  omega

def goodS (a b : ℕ) : Finset ℕ := (Finset.Ico a b).filter (fun m => excB m = false)

lemma goodS_card_add (a b : ℕ) (h : a ≤ b) : (goodS a b).card + (cntE b - cntE a) = b - a := by
  have hsplit : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) h]
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hcb : cntE b = cntE a + ((Finset.Ico a b).filter (fun m => excB m = true)).card := by
    unfold cntE; rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have := Finset.card_filter_add_card_filter_not (s := Finset.Ico a b) (p := fun m => excB m = false)
  simp only [Bool.not_eq_false, Nat.card_Ico] at this
  unfold goodS; omega

/-- **Good count on aligned intervals.** -/
lemma good_Ico (a k r : ℕ) :
    5 * (k * 4 ^ (r + 1)) ≤ 6 * (goodS (a * 4 ^ (r + 1)) ((a + k) * 4 ^ (r + 1))).card + 8 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have m1 : a * 4 ^ (r + 1) ≤ (a + k) * 4 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
    have m2 : (a + k) * 4 ^ (r + 1) ≤ (a + k + 1) * 4 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
    have hsplit : goodS (a * 4 ^ (r + 1)) ((a + (k + 1)) * 4 ^ (r + 1)) =
        goodS (a * 4 ^ (r + 1)) ((a + k) * 4 ^ (r + 1)) ∪ goodS ((a + k) * 4 ^ (r + 1)) ((a + k + 1) * 4 ^ (r + 1)) := by
      unfold goodS; rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico m1 m2, show a + (k + 1) = a + k + 1 by ring]
    have hdisj : Disjoint (goodS (a * 4 ^ (r + 1)) ((a + k) * 4 ^ (r + 1)))
        (goodS ((a + k) * 4 ^ (r + 1)) ((a + k + 1) * 4 ^ (r + 1))) :=
      Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hb := cntE_block (a + k) r
    have hc := goodS_card_add ((a + k) * 4 ^ (r + 1)) ((a + k + 1) * 4 ^ (r + 1)) m2
    have hm := cntE_mono m2
    rw [show (a + k + 1) * 4 ^ (r + 1) = (a + k) * 4 ^ (r + 1) + 4 ^ (r + 1) by ring] at hb hc hm ⊢
    rw [show (k + 1) * 4 ^ (r + 1) = k * 4 ^ (r + 1) + 4 ^ (r + 1) by ring]
    generalize (goodS ((a + k) * 4 ^ (r + 1)) ((a + k) * 4 ^ (r + 1) + 4 ^ (r + 1))).card = G at hc ⊢
    generalize (goodS (a * 4 ^ (r + 1)) ((a + k) * 4 ^ (r + 1))).card = G0 at ih ⊢
    generalize cntE ((a + k) * 4 ^ (r + 1) + 4 ^ (r + 1)) = c1 at hb hc hm
    generalize cntE ((a + k) * 4 ^ (r + 1)) = c0 at hb hc hm
    generalize k * 4 ^ (r + 1) = KQ at ih ⊢
    generalize (a + k) * 4 ^ (r + 1) = AQ at hc
    generalize 4 ^ (r + 1) = Q at hb hc ih ⊢
    omega

/-- A block family. -/
def blk (H xa xb lo hi : ℕ) : Finset ℕ :=
  ((Finset.Ico xa xb) ×ˢ goodS lo hi).image (fun p => tet (2 * p.1) + 6 * tet H + H * p.2)

lemma mod_tet_part (e h x m : ℕ) :
    (tet (2 * x) + 6 * tet (h * 2 ^ e) + h * 2 ^ e * m) % 2 ^ e = tet (2 * x) % 2 ^ e := by
  obtain ⟨c1, hc1⟩ := dvd_H_part e h
  rw [show tet (2 * x) + 6 * tet (h * 2 ^ e) + h * 2 ^ e * m = tet (2 * x) + 2 ^ e * (c1 + h * m) by
    rw [hc1]; ring, Nat.add_mul_mod_self_left]

lemma blk_card (e h q xa xb lo hi : ℕ) (hh : 0 < h) (h1 : q * 2 ^ e ≤ xa) (h2 : xb ≤ (q + 1) * 2 ^ e) :
    (blk (h * 2 ^ e) xa xb lo hi).card = (xb - xa) * (goodS lo hi).card := by
  unfold blk
  rw [Finset.card_image_of_injOn, Finset.card_product, Nat.card_Ico]
  rintro ⟨x, m⟩ hx ⟨x', m'⟩ hx' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico] at hx hx'
  simp only at he
  have hmod : tet (2 * x) % 2 ^ e = tet (2 * x') % 2 ^ e := by
    have := congrArg (· % 2 ^ e) he; rwa [mod_tet_part, mod_tet_part] at this
  have hxx := tet_two_mod_inj e x x' hmod
  have hpos : 0 < 2 ^ e := by positivity
  have : x = x' := by
    have e1 : x = q * 2 ^ e + x % 2 ^ e := by
      have := Nat.div_add_mod x (2 ^ e)
      have hq : x / 2 ^ e = q := by
        apply Nat.div_eq_of_lt_le <;> nlinarith [hx.1.1, hx.1.2]
      rw [hq] at this; linarith
    have e2 : x' = q * 2 ^ e + x' % 2 ^ e := by
      have := Nat.div_add_mod x' (2 ^ e)
      have hq : x' / 2 ^ e = q := by
        apply Nat.div_eq_of_lt_le <;> nlinarith [hx'.1.1, hx'.1.2]
      rw [hq] at this; linarith
    omega
  subst this
  have : h * 2 ^ e * m = h * 2 ^ e * m' := by omega
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h * 2 ^ e) this
  simp [this]

lemma blk_seven (H xa xb lo hi : ℕ) (hh : hi ≤ H ^ 2 + 1) : ∀ n ∈ blk H xa xb lo hi, SumOfAtMost 3 7 n := by
  intro n hn
  simp only [blk, goodS, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at hn
  obtain ⟨⟨x, m⟩, ⟨_, ⟨_, hm⟩, hP⟩, rfl⟩ := hn
  have h6 := six_of_divisor (6 * tet H + H * m) H m (by omega) (notExc_of_excB m hP) rfl
  have := seven_of_six_add _ (2 * x) h6
  rwa [show tet (2 * x) + (6 * tet H + H * m) = tet (2 * x) + 6 * tet H + H * m by ring] at this

lemma blk_range (H xa xb lo hi : ℕ) :
    ∀ n ∈ blk H xa xb lo hi, (H : ℤ) ^ 3 - H + H * lo ≤ n ∧
      3 * (n : ℤ) < 4 * (xb : ℤ) ^ 3 + 3 * ((H : ℤ) ^ 3 - H + H * hi) := by
  intro n hn
  simp only [blk, goodS, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at hn
  obtain ⟨⟨x, m⟩, ⟨⟨_, hx⟩, ⟨hm1, hm2⟩, _⟩, rfl⟩ := hn
  have h6 := six_mul_tet_int H
  have hlz : (3 * tet (2 * x) : ℤ) < 4 * (xb : ℤ) ^ 3 := by exact_mod_cast tet_two_lt x xb hx
  have a1 : (lo : ℤ) ≤ m := by exact_mod_cast hm1
  have a2 : (m : ℤ) < hi := by exact_mod_cast hm2
  have hH : (0 : ℤ) ≤ H := by positivity
  push_cast
  constructor
  · nlinarith [Nat.zero_le (tet (2 * x))]
  · nlinarith

/-- Same scale, disjoint `x`-ranges inside `[0, E)`: disjoint blocks. -/
lemma blk_disj (e h xa xb ya yb lo hi lo' hi' : ℕ) (hx : xb ≤ ya) (hy : yb ≤ 2 ^ e) :
    Disjoint (blk (h * 2 ^ e) xa xb lo hi) (blk (h * 2 ^ e) ya yb lo' hi') := by
  rw [Finset.disjoint_left]; intro n h1 h2
  simp only [blk, Finset.mem_image, Finset.mem_product, Finset.mem_Ico] at h1 h2
  obtain ⟨⟨x, m⟩, ⟨⟨_, hx1⟩, _⟩, rfl⟩ := h1
  obtain ⟨⟨y, m'⟩, ⟨⟨hy1, hy2⟩, _⟩, he⟩ := h2
  simp only at he
  have hmod : tet (2 * y) % 2 ^ e = tet (2 * x) % 2 ^ e := by
    have := congrArg (· % 2 ^ e) he; rwa [mod_tet_part, mod_tet_part] at this
  have := tet_two_mod_inj e y x hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma tet_superadd (a b : ℕ) : tet a + tet b ≤ tet (a + b) := by
  have h1 := six_mul_tet_int a; have h2 := six_mul_tet_int b; have h3 := six_mul_tet_int (a + b)
  have : (6 : ℤ) * (tet (a + b) - tet a - tet b) = 3 * a * b * (a + b) := by push_cast at h3; linear_combination h3 - h1 - h2
  have : (0 : ℤ) ≤ 3 * a * b * (a + b) := by positivity
  have : ((tet a + tet b : ℕ) : ℤ) ≤ tet (a + b) := by push_cast; linarith
  exact_mod_cast this

/-- Lift separation for `H = E = 2^e`: a block with `x ∈ [E, 2E)` misses every block with `x ∈ [0, E)`, `m < H²`. -/
lemma blk_lift_disj (e ya yb lo' hi' : ℕ) (he : 1 ≤ e) (hy : 2 ^ e ≤ ya) (hy2 : yb ≤ 2 * 2 ^ e) :
    Disjoint (blk (1 * 2 ^ e) 0 (2 ^ e) 0 ((2 ^ e) ^ 2)) (blk (1 * 2 ^ e) ya yb lo' hi') := by
  rw [Finset.disjoint_left]; intro n h1 h2
  simp only [blk, goodS, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at h1 h2
  obtain ⟨⟨x, m⟩, ⟨⟨_, hx⟩, ⟨_, hm⟩, _⟩, rfl⟩ := h1
  obtain ⟨⟨y, m'⟩, ⟨⟨hy1, hy2'⟩, _⟩, he'⟩ := h2
  simp only at he'
  have hmod : tet (2 * y) % 2 ^ e = tet (2 * x) % 2 ^ e := by
    have := congrArg (· % 2 ^ e) he'; rwa [mod_tet_part, mod_tet_part] at this
  have hxy := tet_two_mod_inj e y x hmod
  rw [Nat.mod_eq_of_lt hx] at hxy
  have hyx : y = x + 2 ^ e := by
    have := Nat.div_add_mod y (2 ^ e)
    have hq : y / 2 ^ e = 1 := by apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [hq, hxy] at this; omega
  subst hyx
  have hsa := tet_superadd (2 * x) (2 * 2 ^ e)
  rw [show 2 * x + 2 * 2 ^ e = 2 * (x + 2 ^ e) by ring] at hsa
  have h6 := six_mul_tet_int (2 * 2 ^ e)
  set E := 2 ^ e with hE
  have hE2 : (2 : ℤ) ≤ E := by have : 2 ≤ E := by rw [hE]; calc 2 = 2 ^ 1 := by norm_num
                                                                _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
                               exact_mod_cast this
  have hmz : (m : ℤ) + 1 ≤ (E : ℤ) ^ 2 := by have : m + 1 ≤ E ^ 2 := hm; exact_mod_cast this
  have hsz : (tet (2 * x) : ℤ) + tet (2 * E) ≤ tet (2 * (x + E)) := by exact_mod_cast hsa
  have hez : ((tet (2 * (x + E)) + 6 * tet (1 * E) + 1 * E * m' : ℕ) : ℤ) =
      ((tet (2 * x) + 6 * tet (1 * E) + 1 * E * m : ℕ) : ℤ) := by exact_mod_cast he'
  push_cast at hez h6
  have hm0 : (0 : ℤ) ≤ m' := by positivity
  nlinarith

/-- Residue-disjointness inside any window `[qE, (q+1)E)`. -/
lemma blk_disj_win (e h q xa xb ya yb lo hi lo' hi' : ℕ) (hq : q * 2 ^ e ≤ xa) (hx : xb ≤ ya)
    (hy : yb ≤ (q + 1) * 2 ^ e) :
    Disjoint (blk (h * 2 ^ e) xa xb lo hi) (blk (h * 2 ^ e) ya yb lo' hi') := by
  rw [Finset.disjoint_left]; intro n h1 h2
  simp only [blk, Finset.mem_image, Finset.mem_product, Finset.mem_Ico] at h1 h2
  obtain ⟨⟨x, m⟩, ⟨⟨hx0, hx1⟩, _⟩, rfl⟩ := h1
  obtain ⟨⟨y, m'⟩, ⟨⟨hy1, hy2⟩, _⟩, he⟩ := h2
  have hmod : tet (2 * y) % 2 ^ e = tet (2 * x) % 2 ^ e := by
    have := congrArg (· % 2 ^ e) he; rwa [mod_tet_part, mod_tet_part] at this
  have hyx := tet_two_mod_inj e y x hmod
  have hpos : 0 < 2 ^ e := by positivity
  have dy : y / 2 ^ e = q := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have dx : x / 2 ^ e = q := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have := Nat.div_add_mod y (2 ^ e); have := Nat.div_add_mod x (2 ^ e)
  rw [dy] at *; rw [dx] at *
  omega

/-- C-type block: `x = t + E`, `t ∈ [ta, tb)`, `tet(2(t+E)) ≢ tet(2t) (mod 3)`. -/
def blkC (e H ta tb lo hi : ℕ) : Finset ℕ :=
  (((Finset.Ico ta tb).filter (condC (2 ^ e))) ×ˢ goodS lo hi).image
    (fun p => tet (2 * (p.1 + 2 ^ e)) + 6 * tet H + H * p.2)

lemma condC_Ico (k ta w : ℕ) : w / 3 ≤ ((Finset.Ico ta (ta + w)).filter (condC (2 ^ k))).card := by
  classical
  let f : ℕ → ℕ := fun b => if condC (2 ^ k) (ta + 3 * b) then ta + 3 * b
    else if condC (2 ^ k) (ta + 3 * b + 1) then ta + 3 * b + 1 else ta + 3 * b + 2
  have hf : ∀ b, ta + 3 * b ≤ f b ∧ f b ≤ ta + 3 * b + 2 ∧ condC (2 ^ k) (f b) := by
    intro b; simp only [f]
    rcases condC_block k (ta + 3 * b) with h | h | h
    · simp [h]
    · by_cases h0 : condC (2 ^ k) (ta + 3 * b) <;> simp [h0, h]
    · by_cases h0 : condC (2 ^ k) (ta + 3 * b) <;> by_cases h1 : condC (2 ^ k) (ta + 3 * b + 1) <;>
        simp [h0, h1, h] <;> omega
  have hsub : (Finset.range (w / 3)).image f ⊆ (Finset.Ico ta (ta + w)).filter (condC (2 ^ k)) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hb
    obtain ⟨h1, h2, h3⟩ := hf b
    simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, by omega⟩, h3⟩
  have hinj : Set.InjOn f (Finset.range (w / 3)) := by
    intro a _ b _ hab; have := hf a; have := hf b; omega
  rw [← Finset.card_range (w / 3), ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

lemma blkC_card (k h ta tb lo hi : ℕ) (hh : 0 < h) (htb : tb ≤ 2 ^ k) :
    (blkC k (h * 2 ^ k) ta tb lo hi).card = ((Finset.Ico ta tb).filter (condC (2 ^ k))).card * (goodS lo hi).card := by
  unfold blkC
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨t, m⟩ ht ⟨t', m'⟩ ht' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht ht'
  simp only at he
  have hmod : tet (2 * t) % 2 ^ k = tet (2 * t') % 2 ^ k := by
    have := congrArg (· % 2 ^ k) he
    rw [mod_tet_part, mod_tet_part, tet_shift_mod, tet_shift_mod] at this; exact this
  have htt := tet_two_mod_inj k t t' hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htt
  subst htt
  have : h * 2 ^ k * m = h * 2 ^ k * m' := by omega
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h * 2 ^ k) this
  simp [this]

lemma blkC_seven (e H ta tb lo hi : ℕ) (hh : hi ≤ H ^ 2 + 1) : ∀ n ∈ blkC e H ta tb lo hi, SumOfAtMost 3 7 n := by
  intro n hn
  simp only [blkC, goodS, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at hn
  obtain ⟨⟨t, m⟩, ⟨_, ⟨_, hm⟩, hP⟩, rfl⟩ := hn
  have h6 := six_of_divisor (6 * tet H + H * m) H m (by omega) (notExc_of_excB m hP) rfl
  have := seven_of_six_add _ (2 * (t + 2 ^ e)) h6
  rwa [show tet (2 * (t + 2 ^ e)) + (6 * tet H + H * m) = tet (2 * (t + 2 ^ e)) + 6 * tet H + H * m by ring] at this

lemma blkC_range (e H ta tb lo hi : ℕ) :
    ∀ n ∈ blkC e H ta tb lo hi, (H : ℤ) ^ 3 - H + H * lo ≤ n ∧
      3 * (n : ℤ) < 4 * ((tb : ℤ) + 2 ^ e) ^ 3 + 3 * ((H : ℤ) ^ 3 - H + H * hi) := by
  intro n hn
  simp only [blkC, goodS, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at hn
  obtain ⟨⟨t, m⟩, ⟨⟨⟨_, ht⟩, _⟩, ⟨hm1, hm2⟩, _⟩, rfl⟩ := hn
  have h6 := six_mul_tet_int H
  have hlz : (3 * tet (2 * (t + 2 ^ e)) : ℤ) < 4 * ((tb + 2 ^ e : ℕ) : ℤ) ^ 3 := by
    exact_mod_cast tet_two_lt (t + 2 ^ e) (tb + 2 ^ e) (by omega)
  have a1 : (lo : ℤ) ≤ m := by exact_mod_cast hm1
  have a2 : (m : ℤ) < hi := by exact_mod_cast hm2
  have hH : (0 : ℤ) ≤ H := by positivity
  push_cast at hlz ⊢
  constructor
  · nlinarith [Nat.zero_le (tet (2 * (t + 2 ^ e)))]
  · nlinarith

/-- B-type and C-type blocks on `H = 3E`: disjoint (same `t` forces a mod-3 contradiction). -/
lemma blk_blkC_disj (k xa xb ta tb lo hi lo' hi' : ℕ) (hxb : xb ≤ 2 ^ k) (htb : tb ≤ 2 ^ k) :
    Disjoint (blk (3 * 2 ^ k) xa xb lo hi) (blkC k (3 * 2 ^ k) ta tb lo' hi') := by
  rw [Finset.disjoint_left]; intro n hB hC
  simp only [blk, blkC, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at hB hC
  obtain ⟨⟨x, m'⟩, ⟨⟨_, hx⟩, _⟩, hn'⟩ := hB
  obtain ⟨⟨t, m⟩, ⟨⟨⟨_, ht⟩, hcond⟩, _⟩, hn⟩ := hC
  simp only at hn hn'
  have hmod : tet (2 * x) % 2 ^ k = tet (2 * t) % 2 ^ k := by
    have e1 := congrArg (· % 2 ^ k) hn'; have e2 := congrArg (· % 2 ^ k) hn

    rw [mod_tet_part] at e1; rw [mod_tet_part, tet_shift_mod] at e2; omega
  have htt := tet_two_mod_inj k x t hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htt
  subst htt
  apply hcond
  have e : (tet (2 * (x + 2 ^ k)) : ℤ) - tet (2 * x) = 3 * (2 ^ k * m' - 2 ^ k * m) := by
    have := congrArg (fun z : ℕ => (z : ℤ)) (hn'.trans hn.symm); push_cast at this; linarith
  rw [e]; simp

/-- C-type blocks with disjoint `t`-ranges inside `[0, E)`. -/
lemma blkC_disj (k h ta tb ua ub lo hi lo' hi' : ℕ) (htb : tb ≤ ua) (hub : ub ≤ 2 ^ k) :
    Disjoint (blkC k (h * 2 ^ k) ta tb lo hi) (blkC k (h * 2 ^ k) ua ub lo' hi') := by
  rw [Finset.disjoint_left]; intro n h1 h2
  simp only [blkC, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter] at h1 h2
  obtain ⟨⟨t, m⟩, ⟨⟨⟨_, ht⟩, _⟩, _⟩, rfl⟩ := h1
  obtain ⟨⟨u, m'⟩, ⟨⟨⟨hu1, hu2⟩, _⟩, _⟩, he⟩ := h2
  have hmod : tet (2 * u) % 2 ^ k = tet (2 * t) % 2 ^ k := by
    have := congrArg (· % 2 ^ k) he; rwa [mod_tet_part, mod_tet_part, tet_shift_mod, tet_shift_mod] at this
  have := tet_two_mod_inj k u t hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

end Tetrahedral
