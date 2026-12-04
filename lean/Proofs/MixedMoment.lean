import Proofs.WeylBeta
import Proofs.Hua
import Proofs.Decomp

/-!
# A mixed mean value with diminishing ranges (Theorem A), part 1: the differenced sum

For an interval `A = [a₁, a₂]` of positive integers and `H ≥ 1` let

  G(α) = ∑_{x₁, x₂ ∈ A, 0 < |x₁ − x₂| ≤ H} e(α·(Q x₁ − Q x₂)).

**Lemma G.** If `a₂ − a₁ ≤ L`, `a₂ − a₁ + 1 ≤ Y` and every `m ≤ H·L` has at most `D` divisors, then

  ‖G(α)‖² ≤ 2H·(2H·Y + 4D·∑_{m=1}^{HL} F(Y, αm)),

so Lemma S turns this into `≪ H²Y + H·D·(HL·log + (HLY)/(q(1 + HLY|β|)))`.
-/

namespace Weyl

open Finset

/-- Pairs `(h, k)` in any finite set with `|h·k| = n ≥ 1`: at most `4·τ(n)` of them. -/
lemma fiber_card_gen (S : Finset (ℤ × ℤ)) (n : ℕ) (hn : 1 ≤ n) :
    ((S.filter (fun p => (p.1 * p.2).natAbs = n)).card : ℝ) ≤ 4 * n.divisors.card := by
  set T := S.filter (fun p => (p.1 * p.2).natAbs = n)
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1.natAbs, (decide (p.1 < 0), decide (p.2 < 0)))) T := by
    intro p hp p' hp' he
    simp only [T, coe_filter, Set.mem_setOf_eq] at hp hp'
    simp only [Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨h1, h2, h3⟩ := he
    have hp1 : p.1 ≠ 0 := by intro h0; rw [h0] at hp; simp at hp; omega
    have e1 : p.1 = p'.1 := by omega
    have hk : p.2.natAbs = p'.2.natAbs := by
      have a1 := hp.2; have a2 := hp'.2
      rw [Int.natAbs_mul] at a1 a2
      rw [h1] at a1
      have : p'.1.natAbs ≠ 0 := by rw [← h1]; exact Int.natAbs_ne_zero.mpr hp1
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero this) (a1.trans a2.symm)
    have e2 : p.2 = p'.2 := by omega
    exact Prod.ext e1 e2
  have hmaps : ∀ p ∈ T, (fun p : ℤ × ℤ => (p.1.natAbs, (decide (p.1 < 0), decide (p.2 < 0)))) p ∈
      n.divisors ×ˢ (univ : Finset (Bool × Bool)) := by
    intro p hp
    simp only [T, mem_filter] at hp
    simp only [mem_product, Nat.mem_divisors, mem_univ, and_true]
    refine ⟨?_, by omega⟩
    rw [← hp.2, Int.natAbs_mul]; exact dvd_mul_right _ _
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_univ] at this
  simp only [Fintype.card_prod, Fintype.card_bool] at this
  have : (T.card : ℝ) ≤ (n.divisors.card * 4 : ℕ) := by exact_mod_cast this
  push_cast at this; linarith

/-- Shifts `0 < |h| ≤ H`. -/
abbrev Hs (H : ℕ) : Finset ℤ := (Icc (-(H : ℤ)) H).filter (· ≠ 0)

lemma card_Hs (H : ℕ) : ((Hs H).card : ℝ) ≤ 2 * H := by
  have hsub : Hs H ⊆ Icc (-(H : ℤ)) (-1) ∪ Icc 1 (H : ℤ) := by
    intro x hx
    simp only [Hs, mem_filter, mem_Icc] at hx
    simp only [mem_union, mem_Icc]; omega
  have h1 := le_trans (card_le_card hsub) (card_union_le _ _)
  rw [Int.card_Icc, Int.card_Icc] at h1
  have : (Hs H).card ≤ 2 * H := by omega
  exact_mod_cast this

/-- **Rectangular divisor step.** -/
theorem rect_sum_le (α Y : ℝ) (hY : 0 ≤ Y) (H L : ℕ) (D : ℝ)
    (hD : ∀ n ∈ range (H * L), ((n + 1).divisors.card : ℝ) ≤ D) :
    ∑ h ∈ Hs H, ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) ≤
      2 * H * Y + 4 * D * ∑ n ∈ range (H * L), F Y (α * ((n + 1 : ℕ) : ℝ)) := by
  set S := Hs H ×ˢ Icc (-(L : ℤ)) L
  set G : ℕ → ℝ := fun n => F Y (α * (n : ℝ))
  have hG0 : ∀ n, 0 ≤ G n := fun n => F_nonneg _ _ hY
  have hstep1 : ∑ h ∈ Hs H, ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) =
      ∑ p ∈ S, G (p.1 * p.2).natAbs := by
    rw [sum_product]
    refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    simp only [G]
    rw [← F_natAbs]; push_cast; ring_nf
  have hmaps : ∀ p ∈ S, (p.1 * p.2).natAbs ∈ range (H * L + 1) := by
    intro p hp
    simp only [S, mem_product, mem_filter, mem_Icc] at hp
    simp only [mem_range]
    have h1 : p.1.natAbs ≤ H := by omega
    have h2 : p.2.natAbs ≤ L := by omega
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul h1 h2
    omega
  have hstep2 : ∑ p ∈ S, G (p.1 * p.2).natAbs = ∑ n ∈ range (H * L + 1),
      ((S.filter (fun p => (p.1 * p.2).natAbs = n)).card : ℝ) * G n := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
  have hzero : ((S.filter (fun p => (p.1 * p.2).natAbs = 0)).card : ℝ) ≤ 2 * H := by
    have hsub : S.filter (fun p => (p.1 * p.2).natAbs = 0) ⊆ Hs H ×ˢ {0} := by
      intro p hp
      simp only [S, mem_filter, mem_product, Int.natAbs_eq_zero, mul_eq_zero] at hp
      simp only [mem_product, mem_singleton]
      refine ⟨mem_filter.mpr hp.1.1, ?_⟩
      rcases hp.2 with h | h
      · exact absurd h hp.1.1.2
      · exact h
    have h1 := card_le_card hsub
    rw [card_product, card_singleton, mul_one] at h1
    have : ((S.filter (fun p => (p.1 * p.2).natAbs = 0)).card : ℝ) ≤ (Hs H).card := by
      exact_mod_cast h1
    linarith [card_Hs H]
  rw [hstep1, hstep2, sum_range_succ']
  have hrest : ∑ n ∈ range (H * L), ((S.filter (fun p => (p.1 * p.2).natAbs = n + 1)).card
      : ℝ) * G (n + 1) ≤ 4 * D * ∑ n ∈ range (H * L), F Y (α * ((n + 1 : ℕ) : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hc := fiber_card_gen S (n + 1) (by omega)
    have hd := hD n hn
    have hg := hG0 (n + 1)
    calc ((S.filter (fun p => (p.1 * p.2).natAbs = n + 1)).card : ℝ) * G (n + 1)
        ≤ (4 * (n + 1).divisors.card) * G (n + 1) := mul_le_mul_of_nonneg_right hc hg
      _ ≤ (4 * D) * G (n + 1) := by gcongr
      _ = 4 * D * F Y (α * ((n + 1 : ℕ) : ℝ)) := rfl
  have h0 : ((S.filter (fun p => (p.1 * p.2).natAbs = 0)).card : ℝ) * G 0 ≤ 2 * H * Y := by
    calc _ ≤ (2 * H) * G 0 := mul_le_mul_of_nonneg_right hzero (hG0 0)
      _ ≤ 2 * H * Y := by gcongr; exact F_le _ _
  linarith

/-! ### The differenced sum `G` -/

/-- Pairs `(x₁, x₂) ∈ A²` with `0 < |x₁ − x₂| ≤ H`. -/
abbrev PairsH (a₁ a₂ : ℤ) (H : ℕ) : Finset (ℤ × ℤ) :=
  (Icc a₁ a₂ ×ˢ Icc a₁ a₂).filter (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| ≤ H)

/-- `G(α) = ∑_{0 < |x₁ − x₂| ≤ H} e(α(Q x₁ − Q x₂))`. -/
noncomputable def Gd (a₁ a₂ : ℤ) (H : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ PairsH a₁ a₂ H, e (α * ((Q p.1 - Q p.2 : ℤ) : ℝ))

/-- `G` as a sum over shifts `h` of sums over `x`. -/
lemma Gd_eq (a₁ a₂ : ℤ) (H : ℕ) (α : ℝ) :
    Gd a₁ a₂ H α = ∑ h ∈ Hs H, ∑ x ∈ Icc (max a₁ (a₁ - h)) (min a₂ (a₂ - h)),
      e (α * ((Q (x + h) - Q x : ℤ) : ℝ)) := by
  unfold Gd
  have hmaps : ∀ p ∈ PairsH a₁ a₂ H, p.1 - p.2 ∈ Hs H := by
    intro p hp
    simp only [PairsH, mem_filter, mem_product, mem_Icc] at hp
    simp only [Hs, mem_filter, mem_Icc]
    have := abs_le.mp hp.2.2
    refine ⟨⟨by linarith, by linarith⟩, sub_ne_zero.mpr hp.2.1⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun h hh => ?_
  simp only [Hs, mem_filter, mem_Icc] at hh
  refine sum_nbij' (fun p => p.2) (fun y => (y + h, y)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [PairsH, mem_filter, mem_product, mem_Icc] at hp
    simp only [mem_Icc]; omega
  · intro y hy
    simp only [mem_Icc] at hy
    simp only [PairsH, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩, by ring⟩
    rw [show y + h - y = h by ring, abs_le]; constructor <;> omega
  · intro p hp
    simp only [PairsH, mem_filter, mem_product, mem_Icc] at hp
    ext <;> simp <;> omega
  · intro y _; rfl
  · intro p hp
    simp only [PairsH, mem_filter, mem_product, mem_Icc] at hp
    have : p.1 = p.2 + h := by omega
    rw [this]

/-- One differencing of `∑_x e(α(Q(x+h) − Q x))`. -/
lemma inner_sq_le (α Y : ℝ) (h A B : ℤ) (L : ℕ) (hL : B - A ≤ L) (hY : B - A + 1 ≤ Y) (hY0 : 0 ≤ Y) :
    ‖∑ x ∈ Icc A B, e (α * ((Q (x + h) - Q x : ℤ) : ℝ))‖ ^ 2 ≤
      ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) := by
  set φ : ℤ → ℝ := fun x => α * ((Q (x + h) - Q x : ℤ) : ℝ)
  have hd := differencing φ A B L hL
  refine le_trans hd (sum_le_sum fun d _ => ?_)
  have hc : ((Icc (max A (A - d)) (min B (B - d))).card : ℝ) ≤ Y := by
    rw [Int.card_Icc]
    have h1 : (min B (B - d) + 1 - max A (A - d)).toNat ≤ (B - A + 1).toNat := by omega
    have h2 : (((B - A + 1).toNat : ℕ) : ℝ) ≤ Y := by
      rcases le_or_gt 0 (B - A + 1) with h | h
      · have : (((B - A + 1).toNat : ℤ) : ℝ) = ((B - A + 1 : ℤ) : ℝ) := by
          rw [Int.toNat_of_nonneg h]
        push_cast at this hY ⊢; linarith
      · rw [Int.toNat_of_nonpos h.le]; simpa using hY0
    calc ((min B (B - d) + 1 - max A (A - d)).toNat : ℝ) ≤ ((B - A + 1).toNat : ℝ) := by
          exact_mod_cast h1
      _ ≤ Y := h2
  have := lin_bound_F (α * h * d) (α * h * d * (h + d) / 2) (max A (A - d)) (min B (B - d)) Y hc
  have heq : ∑ y ∈ Icc (max A (A - d)) (min B (B - d)), e (φ (y + d) - φ y) =
      ∑ y ∈ Icc (max A (A - d)) (min B (B - d)), e (α * h * d * y + α * h * d * (h + d) / 2) :=
    sum_congr rfl fun y _ => by
      congr 1
      simp only [φ]
      have h2 := two_Q_second_diff h d y
      have h3 : ((Q (y + d + h) - Q (y + d) - (Q (y + h) - Q y) : ℤ) : ℝ) =
          (h : ℝ) * d * (2 * y + h + d) / 2 := by
        have : ((2 * (Q (y + d + h) - Q (y + d) - (Q (y + h) - Q y)) : ℤ) : ℝ) =
            ((h * d * (2 * y + h + d) : ℤ) : ℝ) := by rw [h2]
        push_cast at this ⊢; linarith
      rw [show y + d + h = y + h + d by ring] at h3
      push_cast at h3 ⊢
      rw [show α * (Q (y + d + h) - Q (y + d)) - α * (Q (y + h) - Q y) =
        α * (Q (y + h + d) - Q (y + d) - (Q (y + h) - Q y)) by rw [show y + d + h = y + h + d by ring]; ring]
      rw [h3]; ring
  rw [heq]; exact this

/-- **Lemma G (raw form).** -/
theorem Gd_sq_le (a₁ a₂ : ℤ) (H L : ℕ) (Y : ℝ) (hL : a₂ - a₁ ≤ L) (hY : a₂ - a₁ + 1 ≤ Y)
    (hY0 : 0 ≤ Y) (D : ℝ) (hD : ∀ n ∈ range (H * L), ((n + 1).divisors.card : ℝ) ≤ D) (α : ℝ) :
    ‖Gd a₁ a₂ H α‖ ^ 2 ≤
      2 * H * (2 * H * Y + 4 * D * ∑ n ∈ range (H * L), F Y (α * ((n + 1 : ℕ) : ℝ))) := by
  rw [Gd_eq]
  set T : ℤ → ℝ := fun h => ‖∑ x ∈ Icc (max a₁ (a₁ - h)) (min a₂ (a₂ - h)),
    e (α * ((Q (x + h) - Q x : ℤ) : ℝ))‖
  have h1 : ‖∑ h ∈ Hs H, ∑ x ∈ Icc (max a₁ (a₁ - h)) (min a₂ (a₂ - h)),
      e (α * ((Q (x + h) - Q x : ℤ) : ℝ))‖ ≤ ∑ h ∈ Hs H, T h := norm_sum_le _ _
  have hCS := sq_sum_le_card_mul_sum_sq (s := Hs H) (f := T)
  have hT : ∀ h ∈ Hs H, T h ^ 2 ≤ ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) := by
    intro h _
    exact inner_sq_le α Y h _ _ L (by omega) (by
      have : ((min a₂ (a₂ - h) - max a₁ (a₁ - h) : ℤ) : ℝ) ≤ ((a₂ - a₁ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : min a₂ (a₂ - h) - max a₁ (a₁ - h) ≤ a₂ - a₁)
      push_cast at this hY ⊢; linarith) hY0
  have hrect := rect_sum_le α Y hY0 H L D hD
  have hcard := card_Hs H
  have hsum0 : 0 ≤ ∑ h ∈ Hs H, T h := sum_nonneg fun h _ => norm_nonneg _
  have hF0 : 0 ≤ ∑ h ∈ Hs H, ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => F_nonneg _ _ hY0
  calc _ ≤ (∑ h ∈ Hs H, T h) ^ 2 := by gcongr
    _ ≤ (Hs H).card * ∑ h ∈ Hs H, T h ^ 2 := hCS
    _ ≤ (Hs H).card * ∑ h ∈ Hs H, ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hT) (Nat.cast_nonneg _)
    _ ≤ 2 * H * ∑ h ∈ Hs H, ∑ d ∈ Icc (-(L : ℤ)) L, F Y (α * h * d) :=
        mul_le_mul_of_nonneg_right hcard hF0
    _ ≤ _ := mul_le_mul_of_nonneg_left hrect (by positivity)

/-! ### A telescoping bound for `∑ 1/(1 + c·m)` -/

lemma sum_inv_one_add_le (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∑ m ∈ Icc 1 L, 1 / (1 + c * m) ≤ Real.log (1 + c * L) / c := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hpos1 : 0 < 1 + c * L := by positivity
    have hpos2 : 0 < 1 + c * ((L + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + c * L) / (1 + c * ((L + 1 : ℕ) : ℝ)) by
      positivity)
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have : (1 + c * L) / (1 + c * ((L + 1 : ℕ) : ℝ)) - 1 = -(c / (1 + c * ((L + 1 : ℕ) : ℝ))) := by
      field_simp; push_cast; ring
    rw [this] at hlog
    have key : 1 / (1 + c * ((L + 1 : ℕ) : ℝ)) ≤
        (Real.log (1 + c * ((L + 1 : ℕ) : ℝ)) - Real.log (1 + c * L)) / c := by
      rw [le_div_iff₀ hc]
      have e : 1 / (1 + c * ((L + 1 : ℕ) : ℝ)) * c = c / (1 + c * ((L + 1 : ℕ) : ℝ)) := by ring
      rw [e]; linarith
    calc ∑ m ∈ Icc 1 L, 1 / (1 + c * m) + 1 / (1 + c * ((L + 1 : ℕ) : ℝ))
        ≤ Real.log (1 + c * L) / c +
          (Real.log (1 + c * ((L + 1 : ℕ) : ℝ)) - Real.log (1 + c * L)) / c := add_le_add ih key
      _ = Real.log (1 + c * ((L + 1 : ℕ) : ℝ)) / c := by ring

/-- `∑_{|m| ≤ L} 1/(1 + c|m|) ≤ 1 + 2·log(1 + cL)/c`. -/
lemma sum_sym_le (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∑ m ∈ Icc (-(L : ℤ)) L, 1 / (1 + c * |(m : ℝ)|) ≤ 1 + 2 * (Real.log (1 + c * L) / c) := by
  have hsplit : Icc (-(L : ℤ)) L = (Icc (-(L : ℤ)) (-1) ∪ {0}) ∪ Icc 1 (L : ℤ) := by
    ext m; simp only [mem_union, mem_Icc, mem_singleton]; omega
  have hd1 : Disjoint (Icc (-(L : ℤ)) (-1)) {0} := by
    rw [disjoint_singleton_right]; simp
  have hd2 : Disjoint (Icc (-(L : ℤ)) (-1) ∪ {0}) (Icc 1 (L : ℤ)) := by
    rw [disjoint_union_left]; constructor
    · rw [disjoint_left]; intro a ha hb; simp only [mem_Icc] at ha hb; omega
    · rw [disjoint_singleton_left]; simp
  have hpos : ∑ m ∈ Icc 1 (L : ℤ), 1 / (1 + c * |(m : ℝ)|) = ∑ m ∈ Icc 1 L, 1 / (1 + c * (m : ℝ)) := by
    refine sum_nbij' (fun m => m.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm; simp; omega
    · intro n _; simp
    · intro m hm
      simp only [mem_Icc] at hm
      have : ((m.toNat : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ m))]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]
  have hneg : ∑ m ∈ Icc (-(L : ℤ)) (-1), 1 / (1 + c * |(m : ℝ)|) =
      ∑ m ∈ Icc 1 (L : ℤ), 1 / (1 + c * |(m : ℝ)|) := by
    refine sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro m _; simp
    · intro m _; simp
    · intro m _; push_cast; rw [abs_neg]
  rw [hsplit, sum_union hd2, sum_union hd1, sum_singleton, hneg, hpos]
  have := sum_inv_one_add_le c hc L
  rw [show (1 : ℝ) / (1 + c * |((0 : ℤ) : ℝ)|) = 1 by simp]; linarith

/-! ### The majorant `V` -/

/-- Half-width of the arc around `a/q`, in units of `1/N`. -/
def Lq (N M q : ℕ) : ℕ := N / (2 * q * M)

/-- `V(j) = ∑_{q ≤ 2M} ∑_{a < q} ∑_{|m| ≤ L_q, j ≡ a(N/q) + m} q⁻¹·(1 + (K/N)|m|)⁻¹`. All residues
`a` (not only reduced ones) are used: this only enlarges `V` and makes its average trivial. -/
noncomputable def Vmaj (N M : ℕ) (K : ℝ) (j : ℤ) : ℝ :=
  ∑ q ∈ Icc 1 (2 * M), ∑ a ∈ range q, ∑ m ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
    if j ≡ a * (N / q : ℕ) + m [ZMOD N] then (1 / (q : ℝ)) * (1 / (1 + K / N * |(m : ℝ)|)) else 0

lemma Vmaj_term_nonneg (N : ℕ) (K : ℝ) (hK : 0 ≤ K) (j : ℤ) (q a : ℕ) (m : ℤ) :
    0 ≤ (if j ≡ a * (N / q : ℕ) + m [ZMOD N] then (1 / (q : ℝ)) * (1 / (1 + K / N * |(m : ℝ)|))
      else 0) := by
  split_ifs
  · have : 0 ≤ K / N * |(m : ℝ)| := by positivity
    positivity
  · exact le_refl _

/-- **The majorant dominates the arc weight of any Dirichlet approximation.** -/
lemma Vmaj_ge (N M : ℕ) (K : ℝ) (hK : 0 ≤ K) (hN0 : 0 < N) (j : ℤ) (q : ℕ) (hq1 : 1 ≤ q)
    (hq2 : q ≤ 2 * M) (hqN : q ∣ N) (a' : ℤ)
    (hβ : |(j : ℝ) / N - a' / q| ≤ 1 / (q * ((2 * M : ℕ) + 1 : ℝ))) :
    (1 / (q : ℝ)) * (1 / (1 + K * |(j : ℝ) / N - a' / q|)) ≤ Vmaj N M K j := by
  obtain ⟨n, hn⟩ := hqN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hnq : N / q = n := by rw [hn]; exact Nat.mul_div_cancel_left n (by omega)
  have hn0 : 0 < n := by rcases Nat.eq_zero_or_pos n with h | h; · rw [h] at hn; omega
                         · exact h
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hM1 : 1 ≤ M := by omega
  set m : ℤ := j - a' * n
  have hdiff : (j : ℝ) / N - a' / q = (m : ℝ) / N := by
    simp only [m]; rw [hn]; push_cast; field_simp
  have hmabs : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hmL : m.natAbs ≤ Lq N M q := by
    unfold Lq
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 2 * q * M)]
    rw [hdiff, abs_div, abs_of_pos hNr, div_le_iff₀ hNr] at hβ
    have : (m.natAbs : ℝ) * (2 * q * M) ≤ N := by
      rw [← hmabs]
      have h1 : |(m : ℝ)| ≤ 1 / (q * ((2 * M : ℕ) + 1 : ℝ)) * N := hβ
      have h2 : |(m : ℝ)| * (q * ((2 * M : ℕ) + 1 : ℝ)) ≤ N := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1; linarith
      have h3 : |(m : ℝ)| * (2 * q * M) ≤ |(m : ℝ)| * (q * ((2 * M : ℕ) + 1 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); push_cast; nlinarith
      linarith
    exact_mod_cast this
  set a : ℕ := (a' % q).toNat
  have ha : (a : ℤ) = a' % q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (show q ≠ 0 by omega)))
  have haq : a ∈ range q := by
    simp only [mem_range]
    have : a' % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq1)
    omega
  have hcong : j ≡ (a : ℤ) * (N / q : ℕ) + m [ZMOD N] := by
    rw [hnq, ha]
    have hdec := Int.emod_add_mul_ediv a' q
    -- j = a' n + m and a' = a'%q + q (a'/q)
    apply (Int.modEq_iff_dvd).mpr
    refine ⟨-(a' / q), ?_⟩
    simp only [m]; rw [hn]; push_cast
    linear_combination (n : ℤ) * hdec
  have hmem : m ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q) := by
    simp only [mem_Icc]; omega
  have hterm : (1 / (q : ℝ)) * (1 / (1 + K * |(j : ℝ) / N - a' / q|)) =
      (if j ≡ a * (N / q : ℕ) + m [ZMOD N] then (1 / (q : ℝ)) * (1 / (1 + K / N * |(m : ℝ)|))
        else 0) := by
    rw [if_pos hcong, hdiff, abs_div, abs_of_pos hNr]; ring_nf
  rw [hterm]
  unfold Vmaj
  have h0 := Vmaj_term_nonneg N K hK j
  calc _ ≤ ∑ m' ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
        (if j ≡ a * (N / q : ℕ) + m' [ZMOD N] then (1 / (q : ℝ)) * (1 / (1 + K / N * |(m' : ℝ)|))
          else 0) := single_le_sum (fun m' _ => h0 q a m') hmem
    _ ≤ ∑ a'' ∈ range q, ∑ m' ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
        (if j ≡ a'' * (N / q : ℕ) + m' [ZMOD N] then (1 / (q : ℝ)) * (1 / (1 + K / N * |(m' : ℝ)|))
          else 0) := single_le_sum (f := fun a'' => ∑ m' ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
            (if j ≡ ((a'' : ℕ) : ℤ) * (N / q : ℕ) + m' [ZMOD N] then
              (1 / (q : ℝ)) * (1 / (1 + K / N * |(m' : ℝ)|)) else 0))
            (fun a'' _ => sum_nonneg fun m' _ => h0 q a'' m') haq
    _ ≤ _ := single_le_sum (f := fun (q' : ℕ) => ∑ a'' ∈ range q', ∑ m' ∈ Icc (-(Lq N M q' : ℤ)) (Lq N M q'),
            (if j ≡ ((a'' : ℕ) : ℤ) * (N / q' : ℕ) + m' [ZMOD N] then
              (1 / (q' : ℝ)) * (1 / (1 + K / N * |(m' : ℝ)|)) else 0))
            (fun q' _ => sum_nonneg fun a'' _ => sum_nonneg fun m' _ => h0 q' a'' m')
            (by simp only [mem_Icc]; omega)

/-! ### Averaging the majorant against `|f_B|⁴` -/

lemma sum_cong_eq (N : ℕ) (hN : 0 < N) (c : ℤ) (g : ℤ → ℝ) (hg : ∀ x k : ℤ, g (x + k * N) = g x) :
    ∑ j ∈ range N, (if (j : ℤ) ≡ c [ZMOD N] then g j else 0) = g c := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  set r : ℕ := (c % N).toNat
  have hr : (r : ℤ) = c % N := Int.toNat_of_nonneg (Int.emod_nonneg _ hNz.ne')
  have hrN : r ∈ range N := by
    simp only [mem_range]; have := Int.emod_lt_of_pos c hNz; omega
  rw [sum_eq_single r]
  · rw [if_pos (by rw [hr]; exact Int.mod_modEq c N)]
    have := hg (c % N) (c / N)
    rw [hr, ← this]; congr 1
    have := Int.emod_add_mul_ediv c N; linarith
  · intro j hj hjr
    rw [if_neg]
    intro hc
    apply hjr
    have h1 : (j : ℤ) % N = c % N := hc
    have hj' : (j : ℤ) < N := by simp only [mem_range] at hj; exact_mod_cast hj
    rw [Int.emod_eq_of_lt (by positivity) hj'] at h1
    omega
  · intro h; exact absurd hrN h

/-- Quadruples `z ∈ [1,R]⁴` with `q ∣ W(z)`. -/
def cntW (R q : ℕ) : ℕ := ((V R).filter (fun z => (q : ℤ) ∣ W z)).card

/-- `(1/q)·∑_{a<q} ‖f_B(a/q + m/N)‖⁴ ≤ #{z : q ∣ W(z)}`. -/
lemma avg_a_le (R q N : ℕ) (hq : 0 < q) (m : ℤ) :
    ∑ a ∈ range q, ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 ≤ q * cntW R q := by
  set x := ∑ a ∈ range q, ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4
  have hx0 : 0 ≤ x := sum_nonneg fun _ _ => by positivity
  have hcx : (x : ℂ) = (q : ℂ) * ∑ z ∈ (V R).filter (fun z => (q : ℤ) ∣ W z),
      e ((m : ℝ) / N * (W z : ℝ)) := by
    simp only [x]; rw [Complex.ofReal_sum]
    simp only [norm_four_eq]
    rw [sum_comm]
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    have hsplit : ∀ a : ℕ, e (((a : ℝ) / q + (m : ℝ) / N) * (W z : ℝ)) =
        e ((m : ℝ) / N * (W z : ℝ)) * e ((a : ℝ) / q * (W z : ℝ)) := by
      intro a; rw [← e_add]; congr 1; ring
    simp only [hsplit]
    rw [← mul_sum, orth q hq (W z)]
    split_ifs <;> ring
  have : x = ‖(x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
  rw [this, hcx, norm_mul]
  have h1 : ‖∑ z ∈ (V R).filter (fun z => (q : ℤ) ∣ W z), e ((m : ℝ) / N * (W z : ℝ))‖ ≤ cntW R q := by
    calc _ ≤ ∑ z ∈ (V R).filter (fun z => (q : ℤ) ∣ W z), ‖e ((m : ℝ) / N * (W z : ℝ))‖ :=
          norm_sum_le _ _
      _ = cntW R q := by simp [norm_e, cntW]
  rw [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- One denominator `q` in the average of the majorant. -/
lemma per_q (N R q n L : ℕ) (hN0 : 0 < N) (hq1 : 1 ≤ q) (hn : N = q * n) (K : ℝ) (hK : 0 ≤ K) :
    ∑ j ∈ range N, (∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L,
      (if (j : ℤ) ≡ a * (N / q : ℕ) + m [ZMOD N] then
        (1 / (q : ℝ)) * (1 / (1 + K / N * |(m : ℝ)|)) else 0)) * ‖fQ ((j : ℝ) / N) R‖ ^ 4 ≤
      (∑ m ∈ Icc (-(L : ℤ)) L, 1 / (1 + K / N * |(m : ℝ)|)) * cntW R q := by
  set w : ℤ → ℝ := fun m => 1 / (1 + K / N * |(m : ℝ)|)
  have hw : ∀ m, 0 ≤ w m := by
    intro m; have : 0 ≤ K / N * |(m : ℝ)| := by positivity
    simp only [w]; positivity
  set g : ℤ → ℝ := fun c => ‖fQ ((c : ℝ) / N) R‖ ^ 4
  have hg : ∀ x k : ℤ, g (x + k * N) = g x := by
    intro x k
    simp only [g]
    have hNr : (N : ℝ) ≠ 0 := by positivity
    rw [show ((x + k * N : ℤ) : ℝ) / N = (x : ℝ) / N + k by push_cast; field_simp, fQ_add_int]
  have hnq : N / q = n := by rw [hn]; exact Nat.mul_div_cancel_left n (by omega)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h; rw [show n = 0 by exact_mod_cast h] at hn; omega
  set T : ℕ → ℤ → ℕ → ℝ := fun a m j =>
    (if (j : ℤ) ≡ a * (N / q : ℕ) + m [ZMOD N] then (1 / (q : ℝ)) * w m else 0)
  have hinner : ∀ (a : ℕ) (m : ℤ), ∑ j ∈ range N, T a m j * g j =
      (1 / (q : ℝ)) * w m * ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 := by
    intro a m
    have : ∀ j ∈ range N, T a m j * g j = (1 / (q : ℝ)) * w m *
        (if (j : ℤ) ≡ a * (N / q : ℕ) + m [ZMOD N] then g j else 0) := by
      intro j _; simp only [T]; split_ifs <;> ring
    have harg : (((a : ℤ) * ((N / q : ℕ) : ℤ) + m : ℤ) : ℝ) / N = (a : ℝ) / q + (m : ℝ) / N := by
      rw [hnq]
      have hN' : (N : ℝ) = q * n := by rw [hn]; push_cast; ring
      push_cast; rw [hN']; field_simp
    rw [sum_congr rfl this, ← mul_sum, sum_cong_eq N hN0 _ g hg]
    simp only [g]; rw [harg]
  calc ∑ j ∈ range N, (∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, T a m j) * g j
      = ∑ j ∈ range N, ∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, T a m j * g j := by
        simp only [sum_mul]
    _ = ∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L, ∑ j ∈ range N, T a m j * g j := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ range q, ∑ m ∈ Icc (-(L : ℤ)) L,
          (1 / (q : ℝ)) * w m * ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 := by
        simp only [hinner]
    _ = ∑ m ∈ Icc (-(L : ℤ)) L, (1 / (q : ℝ)) * w m *
          ∑ a ∈ range q, ‖fQ ((a : ℝ) / q + (m : ℝ) / N) R‖ ^ 4 := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ m ∈ Icc (-(L : ℤ)) L, (1 / (q : ℝ)) * w m * (q * cntW R q) := by
        refine sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_left (avg_a_le R q N (by omega) m)
          (mul_nonneg (by positivity) (hw m))
    _ = (∑ m ∈ Icc (-(L : ℤ)) L, w m) * cntW R q := by
        rw [sum_mul]; refine sum_congr rfl fun m _ => ?_; field_simp

/-- **Average of the majorant.** -/
theorem sum_Vmaj_le (N M R : ℕ) (K : ℝ) (hK : 0 ≤ K) (hN0 : 0 < N)
    (hdvd : ∀ q ∈ Icc 1 (2 * M), q ∣ N) :
    ∑ j ∈ range N, Vmaj N M K j * ‖fQ ((j : ℝ) / N) R‖ ^ 4 ≤
      ∑ q ∈ Icc 1 (2 * M), (∑ m ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
        1 / (1 + K / N * |(m : ℝ)|)) * cntW R q := by
  unfold Vmaj
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨n, hn⟩ := hdvd q hq
  have := per_q N R q n (Lq N M q) hN0 (mem_Icc.mp hq).1 hn K hK
  simp only [sum_mul] at this
  exact this

/-! ### Counting `q ∣ W(z)` -/

theorem sum_cntW_le (R Qm : ℕ) (D' : ℕ)
    (hD' : ∀ z ∈ V R, W z ≠ 0 → (W z).natAbs.divisors.card ≤ D') :
    ∑ q ∈ Icc 1 Qm, cntW R q ≤ Qm * J2 R + D' * R ^ 4 := by
  have h1 : ∑ q ∈ Icc 1 Qm, cntW R q =
      ∑ z ∈ V R, ((Icc 1 Qm).filter (fun q : ℕ => (q : ℤ) ∣ W z)).card := by
    simp only [cntW, card_filter]
    rw [sum_comm]
  have h2 : ∀ z ∈ V R, ((Icc 1 Qm).filter (fun q : ℕ => (q : ℤ) ∣ W z)).card ≤
      Qm * (if W z = 0 then 1 else 0) + D' := by
    intro z hz
    by_cases h0 : W z = 0
    · rw [if_pos h0]
      have := card_filter_le (Icc 1 Qm) (fun q : ℕ => (q : ℤ) ∣ W z)
      simp only [Nat.card_Icc] at this; omega
    · rw [if_neg h0]
      have hsub : (Icc 1 Qm).filter (fun q : ℕ => (q : ℤ) ∣ W z) ⊆ (W z).natAbs.divisors := by
        intro q hq
        simp only [mem_filter] at hq
        rw [Nat.mem_divisors]
        exact ⟨Int.natCast_dvd.mp hq.2, by simpa using h0⟩
      have := le_trans (card_le_card hsub) (hD' z hz h0)
      omega
  rw [h1]
  calc ∑ z ∈ V R, ((Icc 1 Qm).filter (fun q : ℕ => (q : ℤ) ∣ W z)).card
      ≤ ∑ z ∈ V R, (Qm * (if W z = 0 then 1 else 0) + D') := sum_le_sum h2
    _ = Qm * J2 R + D' * R ^ 4 := by
        rw [sum_add_distrib, ← mul_sum, J2_eq, sum_const]
        simp [V, card_product]; ring

/-- `∑_{j<N} ‖f_B(j/N)‖⁴ = N·J₂(R)` for `N > 2R³`. -/
lemma sum_four_eq (R N : ℕ) (hN : 2 * R ^ 3 < N) :
    ∑ j ∈ range N, ‖fQ ((j : ℝ) / N) R‖ ^ 4 = N * J2 R := by
  have hN0 : 0 < N := by omega
  have hc : ((∑ j ∈ range N, ‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) = ((N * J2 R : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [norm_four_eq]
    rw [sum_comm]
    have : ∀ z ∈ V R, ∑ j ∈ range N, e ((j : ℝ) / N * (W z : ℝ)) =
        if W z = 0 then (N : ℂ) else 0 := by
      intro z hz
      apply orth_zero N hN0
      have := W_bound R z hz
      have : (2 * (R : ℤ) ^ 3) < N := by exact_mod_cast hN
      omega
    rw [sum_congr rfl this, ← J2_eq]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  exact_mod_cast hc

/-! ### Splitting `|f_A|²` -/

/-- The Weyl sum over `A = [a₁, a₂]`. -/
noncomputable def fA (a₁ a₂ : ℤ) (α : ℝ) : ℂ := ∑ x ∈ Icc a₁ a₂, e (α * (Q x : ℝ))

/-- Pairs with `|x₁ − x₂| > H`. -/
abbrev PairsFar (a₁ a₂ : ℤ) (H : ℕ) : Finset (ℤ × ℤ) :=
  (Icc a₁ a₂ ×ˢ Icc a₁ a₂).filter (fun p => ¬ (p.1 ≠ p.2 ∧ |p.1 - p.2| ≤ H) ∧ p.1 ≠ p.2)

lemma normSq_fA (a₁ a₂ : ℤ) (H : ℕ) (α : ℝ) :
    ((‖fA a₁ a₂ α‖ ^ 2 : ℝ) : ℂ) = ((Icc a₁ a₂).card : ℂ) + Gd a₁ a₂ H α +
      ∑ p ∈ PairsFar a₁ a₂ H, e (α * ((Q p.1 - Q p.2 : ℤ) : ℝ)) := by
  rw [norm_sq_eq, fA, map_sum, sum_mul_sum, ← sum_product']
  have hterm : ∀ p ∈ Icc a₁ a₂ ×ˢ Icc a₁ a₂, e (α * (Q p.1 : ℝ)) * (starRingEnd ℂ) (e (α * (Q p.2 : ℝ)))
      = e (α * ((Q p.1 - Q p.2 : ℤ) : ℝ)) := by
    intro p _; rw [← e_neg, ← e_add]; congr 1; push_cast; ring
  rw [sum_congr rfl hterm]
  set S := Icc a₁ a₂ ×ˢ Icc a₁ a₂
  rw [← sum_filter_add_sum_filter_not S (fun p => p.1 ≠ p.2 ∧ |p.1 - p.2| ≤ (H : ℤ))]
  rw [← sum_filter_add_sum_filter_not (S.filter (fun p => ¬ (p.1 ≠ p.2 ∧ |p.1 - p.2| ≤ (H : ℤ))))
    (fun p => p.1 ≠ p.2)]
  simp only [filter_filter]
  have hdiag : ∑ p ∈ S.filter (fun p => ¬ (p.1 ≠ p.2 ∧ |p.1 - p.2| ≤ (H : ℤ)) ∧ ¬ p.1 ≠ p.2),
      e (α * ((Q p.1 - Q p.2 : ℤ) : ℝ)) = ((Icc a₁ a₂).card : ℂ) := by
    have : ∀ p ∈ S.filter (fun p => ¬ (p.1 ≠ p.2 ∧ |p.1 - p.2| ≤ (H : ℤ)) ∧ ¬ p.1 ≠ p.2),
        e (α * ((Q p.1 - Q p.2 : ℤ) : ℝ)) = 1 := by
      intro p hp
      simp only [mem_filter, not_not] at hp
      rw [hp.2.2, sub_self]; simp [e]
    rw [sum_congr rfl this, sum_const, nsmul_one]
    congr 1
    refine card_nbij' (fun p => p.1) (fun x => (x, x)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, coe_filter, mem_product, Set.mem_setOf_eq] at hp
      exact hp.1.1
    · intro x hx
      simp only [S, coe_filter, mem_product, Set.mem_setOf_eq, coe_Icc, Set.mem_Icc] at hx ⊢
      simp only [mem_Icc]; refine ⟨⟨hx, hx⟩, by simp, by simp⟩
    · intro p hp
      simp only [S, coe_filter, mem_product, Set.mem_setOf_eq, not_not] at hp
      ext <;> simp [hp.2.2]
    · intro x _; rfl
  rw [hdiag, Gd, PairsH, PairsFar]
  ring

/-- `3·|Q x − Q y| ≥ |x − y|·a²` for `x, y ≥ a ≥ 1`. -/
lemma Q_gap (a x y : ℤ) (ha : 1 ≤ a) (hx : a ≤ x) (hy : a ≤ y) :
    |x - y| * a ^ 2 ≤ 3 * |Q x - Q y| := by
  have h6 := six_Q_sub x y
  have hpos : 2 * a ^ 2 ≤ x ^ 2 + x * y + y ^ 2 - 1 := by nlinarith
  have : |6 * (Q x - Q y)| = |x - y| * (x ^ 2 + x * y + y ^ 2 - 1) := by
    rw [h6, abs_mul, abs_of_pos (by nlinarith : (0 : ℤ) < x ^ 2 + x * y + y ^ 2 - 1)]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 6)] at this
  nlinarith [abs_nonneg (x - y)]

/-- Far pairs contribute nothing against `|f_B|⁴`. -/
lemma far_vanish (a₁ a₂ : ℤ) (X H R N : ℕ) (ha : 1 ≤ a₁) (hX : a₂ ≤ X)
    (hfar : 6 * (R : ℤ) ^ 3 < ((H : ℤ) + 1) * a₁ ^ 2) (hN : (X : ℤ) ^ 3 + 2 * R ^ 3 < N) :
    ∑ j ∈ range N, (∑ p ∈ PairsFar a₁ a₂ H, e ((j : ℝ) / N * ((Q p.1 - Q p.2 : ℤ) : ℝ))) *
      ((‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) = 0 := by
  have hN0 : 0 < N := by
    have : (0 : ℤ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  simp only [norm_four_eq, sum_mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z hz => ?_
  have hsplit : ∀ j : ℕ, e ((j : ℝ) / N * ((Q p.1 - Q p.2 : ℤ) : ℝ)) * e ((j : ℝ) / N * (W z : ℝ)) =
      e ((j : ℝ) / N * ((Q p.1 - Q p.2 + W z : ℤ) : ℝ)) := by
    intro j; rw [← e_add]; congr 1; push_cast; ring
  simp only [hsplit]
  simp only [PairsFar, mem_filter, mem_product, mem_Icc] at hp
  have hd : (H : ℤ) + 1 ≤ |p.1 - p.2| := by
    rcases hp with ⟨_, h1, h2⟩
    push Not at h1
    by_contra hc; push Not at hc
    exact absurd (h1 h2) (by omega)
  have hgap := Q_gap a₁ p.1 p.2 ha hp.1.1.1 hp.1.2.1
  have hW := W_bound R z hz
  have hbig : 6 * (R : ℤ) ^ 3 < 3 * |Q p.1 - Q p.2| := by
    calc 6 * (R : ℤ) ^ 3 < ((H : ℤ) + 1) * a₁ ^ 2 := hfar
      _ ≤ |p.1 - p.2| * a₁ ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ ≤ _ := hgap
  have hr1 := Q_range p.1 X (by omega) (by omega)
  have hr2 := Q_range p.2 X (by omega) (by omega)
  rw [orth_zero N hN0]
  · rw [if_neg]; intro h0
    have : |Q p.1 - Q p.2| = |W z| := by rw [show Q p.1 - Q p.2 = -W z by linarith, abs_neg]
    omega
  · have : |Q p.1 - Q p.2| ≤ (X : ℤ) ^ 3 := by rw [abs_le]; constructor <;> linarith
    have := abs_add_le (Q p.1 - Q p.2) (W z)
    omega

/-- **Diagonal / off-diagonal split.** -/
theorem split_bound (a₁ a₂ : ℤ) (X H R N : ℕ) (ha : 1 ≤ a₁) (hX : a₂ ≤ X)
    (hfar : 6 * (R : ℤ) ^ 3 < ((H : ℤ) + 1) * a₁ ^ 2) (hN : (X : ℤ) ^ 3 + 2 * R ^ 3 < N) :
    ∑ j ∈ range N, ‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4 ≤
      (Icc a₁ a₂).card * ∑ j ∈ range N, ‖fQ ((j : ℝ) / N) R‖ ^ 4 +
        ∑ j ∈ range N, ‖Gd a₁ a₂ H ((j : ℝ) / N)‖ * ‖fQ ((j : ℝ) / N) R‖ ^ 4 := by
  set T := ∑ j ∈ range N, ‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4
  have hc : (T : ℂ) = ((Icc a₁ a₂).card : ℂ) * ∑ j ∈ range N, ((‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) +
      ∑ j ∈ range N, Gd a₁ a₂ H ((j : ℝ) / N) * ((‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) := by
    simp only [T]; rw [Complex.ofReal_sum]
    have : ∀ j ∈ range N, ((‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) =
        ((Icc a₁ a₂).card : ℂ) * ((‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) +
        Gd a₁ a₂ H ((j : ℝ) / N) * ((‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) +
        (∑ p ∈ PairsFar a₁ a₂ H, e ((j : ℝ) / N * ((Q p.1 - Q p.2 : ℤ) : ℝ))) *
          ((‖fQ ((j : ℝ) / N) R‖ ^ 4 : ℝ) : ℂ) := by
      intro j _
      rw [Complex.ofReal_mul, normSq_fA a₁ a₂ H]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib,
      far_vanish a₁ a₂ X H R N ha hX hfar hN, mul_sum]; ring
  have hT : T = (T : ℂ).re := by simp
  rw [hT, hc, Complex.add_re]
  apply add_le_add
  · rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  · refine le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) (le_of_eq ?_))
    refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Lemma G, pointwise against the majorant.** With `M = H·L` and `K = 2YM`:
`‖G(j/N)‖² ≤ 2H(2HY + 24DM(1 + log 2M)) + 8HD(1 + log M)·K·V(j)`. -/
theorem Gd_pointwise (a₁ a₂ : ℤ) (H L N : ℕ) (Y : ℝ) (hL : a₂ - a₁ ≤ L) (hY : a₂ - a₁ + 1 ≤ Y)
    (hY0 : 0 ≤ Y) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (H * L), ((n + 1).divisors.card : ℝ) ≤ D) (hHL : 1 ≤ H * L)
    (hdvd : ∀ q ∈ Icc 1 (2 * (H * L)), q ∣ N) (hN0 : 0 < N) (j : ℕ) :
    ‖Gd a₁ a₂ H ((j : ℝ) / N)‖ ^ 2 ≤
      2 * H * (2 * H * Y + 4 * D * (6 * (H * L : ℕ) * (1 + Real.log (2 * (H * L : ℕ))))) +
      8 * H * D * (1 + Real.log (H * L : ℕ)) * (2 * Y * (H * L : ℕ)) *
        Vmaj N (H * L) (2 * Y * (H * L : ℕ)) j := by
  set M := H * L with hMdef
  set α : ℝ := (j : ℝ) / N
  set K : ℝ := 2 * Y * M
  have hK0 : 0 ≤ K := by positivity
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hHL
  obtain ⟨a, q, hq0, hqM, hcop, hβ⟩ := dirichlet_coprime α (2 * M) (by omega)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqM' : (q : ℝ) ≤ 2 * M := by exact_mod_cast hqM
  have hβ' : |α - a / q| ≤ 1 / (2 * q * M) := by
    refine le_trans hβ (one_div_le_one_div_of_le (by positivity) ?_)
    push_cast; nlinarith
  have hS := lemmaS α a q M hq0 hcop hHL hβ' Y hY0
  rw [← sum_range_succ_eq_Icc (fun m => F Y (α * m))] at hS
  have hG := Gd_sq_le a₁ a₂ H L Y hL hY hY0 D hD α
  -- first term
  have h1 : 2 * ((M : ℝ) + q) * (1 + Real.log q) ≤ 6 * M * (1 + Real.log (2 * M)) := by
    have hlog : Real.log q ≤ Real.log (2 * M) := Real.log_le_log hqr hqM'
    have : 0 ≤ 1 + Real.log q := by have := Real.log_nonneg (by exact_mod_cast hq0 : (1 : ℝ) ≤ q); linarith
    nlinarith
  -- second term via the majorant
  have hV := Vmaj_ge N M K hK0 hN0 j q hq0 hqM (hdvd q (by simp only [mem_Icc]; omega)) a
    (by push_cast at hβ ⊢; exact hβ)
  have h2 : 2 * Y * M / (q * (1 + 2 * Y * M * |α - a / q|)) ≤ K * Vmaj N M K j := by
    have : 2 * Y * M / (q * (1 + 2 * Y * M * |α - a / q|)) =
        K * ((1 / (q : ℝ)) * (1 / (1 + K * |(((j : ℤ) : ℝ)) / N - a / q|))) := by
      simp only [K, α]; push_cast; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hV hK0
  have hlogM : 0 ≤ 1 + Real.log M := by have := Real.log_nonneg hMr; linarith
  have hS' : ∑ n ∈ range M, F Y (α * ((n + 1 : ℕ) : ℝ)) ≤
      6 * M * (1 + Real.log (2 * M)) + (1 + Real.log M) * (K * Vmaj N M K j) := by
    have : ∑ n ∈ range M, F Y (α * ((n + 1 : ℕ) : ℝ)) = ∑ n ∈ range M, F Y (α * ((n : ℝ) + 1)) := by
      push_cast; rfl
    rw [this]
    have h3 := mul_le_mul_of_nonneg_left h2 hlogM
    push_cast at hS ⊢; linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  calc ‖Gd a₁ a₂ H α‖ ^ 2 ≤ 2 * H * (2 * H * Y + 4 * D * ∑ n ∈ range M, F Y (α * ((n + 1 : ℕ) : ℝ))) := hG
    _ ≤ 2 * H * (2 * H * Y + 4 * D * (6 * M * (1 + Real.log (2 * M)) +
          (1 + Real.log M) * (K * Vmaj N M K j))) := by gcongr
    _ = _ := by push_cast; ring

/-! ### Theorem A -/

/-- **Theorem A (mixed mean value with diminishing ranges).** Let `A = [a₁, a₂]` with
`1 ≤ a₁`, `a₂ ≤ X`, `a₂ − a₁ ≤ L`, `a₂ − a₁ + 1 ≤ Y`, and let `H` satisfy `6R³ < (H+1)a₁²`.
With `M = HL`, `K = 2YM`, if every `n ≤ M` has at most `D` divisors, every nonzero `W(z)`
(`z ∈ [1,R]⁴`) has at most `D'`, every `q ≤ 2M` divides `N`, `X³ + 2R³ < N` and `K ≤ N`, then

  ∑_{j<N} ‖f_A(j/N)‖²‖f_B(j/N)‖⁴ ≤ N·(|A|·J₂(R) + √(J₂(R)·B)),

  B = 2H(2HY + 24DM(1 + log 2M))·J₂(R) + 8HD(1 + log M)(1 + 2 log(1+Y))·(2M·J₂(R) + D'R⁴).

Here `f_B(α) = ∑_{y ≤ R} e(αQ(y))`, so the left side is `N` times the number of solutions of
`Q(x₁) + Q(y₁) + Q(y₂) = Q(x₂) + Q(y₃) + Q(y₄)` with `x ∈ A`, `y ≤ R`. -/
theorem theoremA (a₁ a₂ : ℤ) (X H L R N : ℕ) (Y : ℝ) (ha : 1 ≤ a₁) (hX : a₂ ≤ X)
    (hL : a₂ - a₁ ≤ L) (hY : a₂ - a₁ + 1 ≤ Y) (hY1 : 1 ≤ Y)
    (hfar : 6 * (R : ℤ) ^ 3 < ((H : ℤ) + 1) * a₁ ^ 2) (hHL : 1 ≤ H * L)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ n ∈ range (H * L), ((n + 1).divisors.card : ℝ) ≤ D)
    (D' : ℕ) (hD' : ∀ z ∈ V R, W z ≠ 0 → (W z).natAbs.divisors.card ≤ D')
    (hdvd : ∀ q ∈ Icc 1 (2 * (H * L)), q ∣ N) (hN : (X : ℤ) ^ 3 + 2 * R ^ 3 < N)
    (hKN : 2 * Y * (H * L : ℕ) ≤ N) :
    ∑ j ∈ range N, ‖fA a₁ a₂ ((j : ℝ) / N)‖ ^ 2 * ‖fQ ((j : ℝ) / N) R‖ ^ 4 ≤
      N * ((Icc a₁ a₂).card * (J2 R : ℝ) + Real.sqrt ((J2 R : ℝ) *
        (2 * H * (2 * H * Y + 4 * D * (6 * (H * L : ℕ) * (1 + Real.log (2 * (H * L : ℕ))))) * J2 R +
         8 * H * D * (1 + Real.log (H * L : ℕ)) * (1 + 2 * Real.log (1 + Y)) *
           (2 * (H * L : ℕ) * J2 R + D' * (R : ℝ) ^ 4)))) := by
  set M := H * L with hMdef
  set K : ℝ := 2 * Y * M
  have hN0 : 0 < N := by
    have : (0 : ℤ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hHL
  have hK : 0 < K := by positivity
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have h2R : 2 * R ^ 3 < N := by
    have hX3 : (0 : ℤ) ≤ (X : ℤ) ^ 3 := by positivity
    have : (2 * R ^ 3 : ℤ) < N := by linarith
    exact_mod_cast this
  set fB : ℕ → ℝ := fun j => ‖fQ ((j : ℝ) / N) R‖ ^ 4
  set g : ℕ → ℝ := fun j => ‖Gd a₁ a₂ H ((j : ℝ) / N)‖
  have hfB0 : ∀ j, 0 ≤ fB j := fun j => by positivity
  have hS4 : ∑ j ∈ range N, fB j = N * J2 R := sum_four_eq R N h2R
  set c1 : ℝ := 2 * H * (2 * H * Y + 4 * D * (6 * M * (1 + Real.log (2 * M))))
  set c2 : ℝ := 8 * H * D * (1 + Real.log M) * K
  set Bq : ℝ := 2 * H * (2 * H * Y + 4 * D * (6 * (M : ℕ) * (1 + Real.log (2 * (M : ℕ))))) * J2 R +
         8 * H * D * (1 + Real.log (M : ℕ)) * (1 + 2 * Real.log (1 + Y)) *
           (2 * (M : ℕ) * J2 R + D' * (R : ℝ) ^ 4)
  -- step 1: split
  have hsplit := split_bound a₁ a₂ X H R N ha hX hfar hN
  -- step 2: the second moment of G against |f_B|⁴
  have hpt : ∀ j ∈ range N, g j ^ 2 * fB j ≤ c1 * fB j + c2 * (Vmaj N M K j * fB j) := by
    intro j _
    have := Gd_pointwise a₁ a₂ H L N Y hL hY hY0 D hD0 hD hHL hdvd hN0 j
    have h := mul_le_mul_of_nonneg_right this (hfB0 j)
    refine le_trans h (le_of_eq ?_)
    simp only [c1, c2, K, hMdef]; ring
  have hVsum := sum_Vmaj_le N M R K hK.le hN0 hdvd
  have hWq : ∀ q ∈ Icc 1 (2 * M), (∑ m ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
      1 / (1 + K / N * |(m : ℝ)|)) ≤ 1 + 2 * N * Real.log (1 + Y) / K := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hc : 0 < K / N := by positivity
    have := sum_sym_le (K / N) hc (Lq N M q)
    have hLq : K / N * (Lq N M q : ℝ) ≤ Y := by
      have h1 : (Lq N M q : ℝ) * (2 * q * M) ≤ N := by
        have := Nat.div_mul_le_self N (2 * q * M)
        unfold Lq; exact_mod_cast this
      have h2 : (2 * M : ℝ) ≤ 2 * q * M := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith
      have h3 : (Lq N M q : ℝ) * (2 * M) ≤ N := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Lq N M q)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
      simp only [K]
      nlinarith [mul_le_mul_of_nonneg_left h3 hY0]
    have hlog : Real.log (1 + K / N * (Lq N M q : ℝ)) ≤ Real.log (1 + Y) :=
      Real.log_le_log (by positivity) (by linarith)
    calc _ ≤ 1 + 2 * (Real.log (1 + K / N * (Lq N M q : ℝ)) / (K / N)) := this
      _ ≤ 1 + 2 * (Real.log (1 + Y) / (K / N)) := by gcongr
      _ = 1 + 2 * N * Real.log (1 + Y) / K := by field_simp
  have hcnt := sum_cntW_le R (2 * M) D' hD'
  have hcntR : (∑ q ∈ Icc 1 (2 * M), (cntW R q : ℝ)) ≤ 2 * M * J2 R + D' * (R : ℝ) ^ 4 := by
    exact_mod_cast hcnt
  have hlogY : 0 ≤ Real.log (1 + Y) := Real.log_nonneg (by linarith)
  have hVtot : ∑ j ∈ range N, Vmaj N M K j * fB j ≤
      (1 + 2 * N * Real.log (1 + Y) / K) * (2 * M * J2 R + D' * (R : ℝ) ^ 4) := by
    refine le_trans hVsum ?_
    calc ∑ q ∈ Icc 1 (2 * M), (∑ m ∈ Icc (-(Lq N M q : ℤ)) (Lq N M q),
          1 / (1 + K / N * |(m : ℝ)|)) * cntW R q
        ≤ ∑ q ∈ Icc 1 (2 * M), (1 + 2 * N * Real.log (1 + Y) / K) * cntW R q :=
          sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hWq q hq) (Nat.cast_nonneg _)
      _ = (1 + 2 * N * Real.log (1 + Y) / K) * ∑ q ∈ Icc 1 (2 * M), (cntW R q : ℝ) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcntR (by positivity)
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ 1 + Real.log M := by have := Real.log_nonneg hMr; linarith
    positivity
  have hXb : ∑ j ∈ range N, g j ^ 2 * fB j ≤ N * Bq := by
    calc ∑ j ∈ range N, g j ^ 2 * fB j ≤ ∑ j ∈ range N, (c1 * fB j + c2 * (Vmaj N M K j * fB j)) :=
          sum_le_sum hpt
      _ = c1 * ∑ j ∈ range N, fB j + c2 * ∑ j ∈ range N, Vmaj N M K j * fB j := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ c1 * (N * J2 R) + c2 * ((1 + 2 * N * Real.log (1 + Y) / K) *
            (2 * M * J2 R + D' * (R : ℝ) ^ 4)) := by
          rw [hS4]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hVtot hc2)
      _ ≤ N * Bq := by
          have hc2' : c2 * (1 + 2 * N * Real.log (1 + Y) / K) ≤
              N * (8 * H * D * (1 + Real.log M) * (1 + 2 * Real.log (1 + Y))) := by
            simp only [c2]
            have e : 8 * H * D * (1 + Real.log M) * K * (1 + 2 * N * Real.log (1 + Y) / K) =
                8 * H * D * (1 + Real.log M) * (K + 2 * N * Real.log (1 + Y)) := by
              field_simp
            rw [e]
            have h8 : 0 ≤ 8 * H * D * (1 + Real.log M) := by
              have : 0 ≤ 1 + Real.log M := by have := Real.log_nonneg hMr; linarith
              positivity
            have : K + 2 * N * Real.log (1 + Y) ≤ N * (1 + 2 * Real.log (1 + Y)) := by
              simp only [K]; push_cast at hKN; nlinarith
            nlinarith [mul_le_mul_of_nonneg_left this h8]
          have hpos : 0 ≤ 2 * M * (J2 R : ℝ) + D' * (R : ℝ) ^ 4 := by positivity
          have := mul_le_mul_of_nonneg_right hc2' hpos
          simp only [Bq, c1]; push_cast
          nlinarith [this]
  -- step 3: Cauchy–Schwarz
  have hCS := sum_mul_sq_le_sq_mul_sq (range N) (fun j => g j * Real.sqrt (fB j))
    (fun j => Real.sqrt (fB j))
  have hsq : ∀ j, Real.sqrt (fB j) ^ 2 = fB j := fun j => Real.sq_sqrt (hfB0 j)
  have hU : ∑ j ∈ range N, g j * fB j ≤ N * Real.sqrt ((J2 R : ℝ) * Bq) := by
    have e1 : ∑ j ∈ range N, (g j * Real.sqrt (fB j)) * Real.sqrt (fB j) = ∑ j ∈ range N, g j * fB j := by
      refine sum_congr rfl fun j _ => ?_; rw [mul_assoc, ← sq, hsq]
    have e2 : ∑ j ∈ range N, (g j * Real.sqrt (fB j)) ^ 2 = ∑ j ∈ range N, g j ^ 2 * fB j := by
      refine sum_congr rfl fun j _ => ?_; rw [mul_pow, hsq]
    have e3 : ∑ j ∈ range N, Real.sqrt (fB j) ^ 2 = ∑ j ∈ range N, fB j := by simp only [hsq]
    rw [e1, e2, e3, hS4] at hCS
    have hU0 : 0 ≤ ∑ j ∈ range N, g j * fB j := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hfB0 j)
    have hJ0 : (0 : ℝ) ≤ J2 R := Nat.cast_nonneg _
    have hle : (∑ j ∈ range N, g j * fB j) ^ 2 ≤ (N * Real.sqrt ((J2 R : ℝ) * Bq)) ^ 2 := by
      have hB0 : 0 ≤ Bq := by
        by_contra hneg; push Not at hneg
        have : (∑ j ∈ range N, g j ^ 2 * fB j) ≥ 0 := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hfB0 j)
        nlinarith
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hJ0 hB0)]
      calc _ ≤ (∑ j ∈ range N, g j ^ 2 * fB j) * (N * J2 R) := hCS
        _ ≤ (N * Bq) * (N * J2 R) := mul_le_mul_of_nonneg_right hXb (by positivity)
        _ = (N : ℝ) ^ 2 * (J2 R * Bq) := by ring
    exact (pow_le_pow_iff_left₀ hU0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hle
  calc _ ≤ (Icc a₁ a₂).card * ∑ j ∈ range N, fB j + ∑ j ∈ range N, g j * fB j := hsplit
    _ ≤ (Icc a₁ a₂).card * (N * J2 R) + N * Real.sqrt ((J2 R : ℝ) * Bq) := by rw [hS4]; linarith
    _ = _ := by ring

end Weyl

#print axioms Weyl.theoremA
