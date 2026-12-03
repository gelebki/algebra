import Mathlib

/-!
# Weyl's inequality for sums over tetrahedral numbers

Milestone (a) of the circle method for tetrahedral numbers. With `P(x) = (x³ − x)/6` and

  f(α) = ∑_{x=1}^{X} e(α·P(x)),   e(t) = exp(2πit),

Weyl's inequality bounds `|f(α)|` whenever `α` is close to a rational `a/q`:

  |f(α)|⁴ ≤ (2X+1)·[(4X+1)·X + 4·D·(X²/q + 1)·(6X + q·(1 + log q))],

where `D` bounds the number of divisors of every `n ≤ X²`. So `|f(α)|` is much smaller than `X`
unless `q` is small or very large.

Proof: two Weyl differencings (van der Corput) turn the cubic phase into linear ones,
a geometric series bounds each linear sum by `min(X, 1/(2‖β‖))`, and the spacing of `a·r/q`
bounds the sum of these minima.
-/

namespace Weyl

open Complex Finset

/-! ### The exponential `e(t)` and the distance to the nearest integer -/

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (I * ((2 * Real.pi * t : ℝ) : ℂ))

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, Complex.norm_exp]; simp

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma e_neg (t : ℝ) : e (-t) = (starRingEnd ℂ) (e t) := by
  rw [e, e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; push_cast; ring

lemma e_natCast_mul (t : ℝ) (n : ℕ) : e (t * n) = e t ^ n := by
  rw [e, e, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- Distance from `t` to the nearest integer. -/
noncomputable def nd (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

lemma nd_nonneg (t : ℝ) : 0 ≤ nd t :=
  le_min (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

lemma nd_le_half (t : ℝ) : nd t ≤ 1 / 2 := by
  unfold nd
  rcases le_total (Int.fract t) (1 / 2) with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

lemma nd_neg (t : ℝ) : nd (-t) = nd t := by
  unfold nd
  by_cases h : Int.fract t = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]; rw [min_comm]; ring_nf

lemma nd_add_int (t : ℝ) (k : ℤ) : nd (t + k) = nd t := by
  unfold nd; rw [Int.fract_add_intCast]

/-- `nd t = |t − k|` for some integer `k`. -/
lemma nd_eq_abs (t : ℝ) : ∃ k : ℤ, nd t = |t - k| := by
  unfold nd
  rcases le_total (Int.fract t) (1 - Int.fract t) with h | h
  · refine ⟨⌊t⌋, ?_⟩
    rw [min_eq_left h, Int.fract]
    exact (abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))).symm
  · refine ⟨⌊t⌋ + 1, ?_⟩
    rw [min_eq_right h]
    have h1 := Int.fract_lt_one t
    have : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = Int.fract t - 1 := by
      rw [Int.fract]; push_cast; ring
    rw [this, abs_of_neg (by linarith)]
    ring

/-- `|sin(πt)| ≥ 2·nd t` (Jordan's inequality). -/
lemma two_nd_le_abs_sin (t : ℝ) : 2 * nd t ≤ |Real.sin (Real.pi * t)| := by
  obtain ⟨k, hk⟩ := nd_eq_abs t
  set d := t - k with hd
  have hs : Real.sin (Real.pi * t) = (-1) ^ k * Real.sin (Real.pi * d) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; rw [hd]; ring
  have hd2 : |d| ≤ 1 / 2 := hk ▸ nd_le_half t
  have hsd : |Real.sin (Real.pi * d)| = Real.sin (Real.pi * |d|) := by
    have hpi := Real.pi_pos
    have hnn : 0 ≤ Real.sin (Real.pi * |d|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [abs_nonneg d])
    rcases le_or_gt 0 d with h | h
    · rw [abs_of_nonneg h] at hnn ⊢; exact abs_of_nonneg hnn
    · rw [abs_of_neg h] at hnn ⊢
      rw [show Real.pi * d = -(Real.pi * -d) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg hnn
  have hj := Real.mul_le_sin (x := Real.pi * |d|) (by positivity)
    (by nlinarith [Real.pi_pos, abs_nonneg d])
  have hpi := Real.pi_pos
  rw [hs, abs_mul, abs_neg_one_zpow, one_mul, hsd, hk]
  have : 2 / Real.pi * (Real.pi * |d|) = 2 * |d| := by field_simp
  linarith

/-- `‖e(β) − 1‖ ≥ 4·nd β`. -/
lemma four_nd_le_norm_e_sub_one (β : ℝ) : 4 * nd β ≤ ‖e β - 1‖ := by
  have h := norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * β)
  rw [e, h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show 2 * Real.pi * β / 2 = Real.pi * β by ring]
  have := two_nd_le_abs_sin β
  norm_num
  linarith

/-! ### Linear sums -/

lemma Icc_eq_image (A B : ℤ) : Icc A B =
    (range (B + 1 - A).toNat).image (fun k : ℕ => A + (k : ℤ)) := by
  ext x
  simp only [mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(x - A).toNat, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; omega

/-- **Linear sums.** If `β` is not an integer, `‖∑_{x=A}^{B} e(βx)‖ ≤ 1/(2·nd β)`. -/
lemma lin_bound (β : ℝ) (A B : ℤ) (h : 0 < nd β) :
    ‖∑ x ∈ Icc A B, e (β * x)‖ ≤ 1 / (2 * nd β) := by
  set N := (B + 1 - A).toNat
  have hr : ‖e β - 1‖ ≠ 0 := by
    have := four_nd_le_norm_e_sub_one β; exact ne_of_gt (by linarith)
  have hr1 : e β ≠ 1 := fun h1 => hr (by rw [h1, sub_self, norm_zero])
  have hsum : ∑ x ∈ Icc A B, e (β * x) = e (β * A) * ∑ k ∈ range N, e β ^ k := by
    rw [Icc_eq_image, sum_image (fun a _ b _ h => by simpa using h), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← e_natCast_mul, ← e_add]; congr 1; push_cast; ring
  rw [hsum, geom_sum_eq hr1, norm_mul, norm_e, one_mul, norm_div]
  have h1 : ‖e β ^ N - 1‖ ≤ 2 := by
    calc ‖e β ^ N - 1‖ ≤ ‖e β ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  have h2 := four_nd_le_norm_e_sub_one β
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [norm_nonneg (e β ^ N - 1)]

/-- The bound `min(M, 1/(2‖t‖))`, read as `M` when `t` is an integer. -/
noncomputable def F (M t : ℝ) : ℝ := if nd t = 0 then M else min M (1 / (2 * nd t))

lemma F_le (M t : ℝ) : F M t ≤ M := by
  unfold F; split_ifs <;> simp

lemma F_nonneg (M t : ℝ) (hM : 0 ≤ M) : 0 ≤ F M t := by
  unfold F; split_ifs with h
  · exact hM
  · exact le_min hM (by have := nd_nonneg t; positivity)

lemma F_neg (M t : ℝ) : F M (-t) = F M t := by unfold F; rw [nd_neg]

lemma F_le_of_nd (M t d : ℝ) (hd : 0 < d) (h : d ≤ nd t) : F M t ≤ 1 / (2 * d) := by
  unfold F
  rw [if_neg (by linarith)]
  exact le_trans (min_le_right _ _) (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma F_mono (M M' t : ℝ) (h : M ≤ M') : F M t ≤ F M' t := by
  unfold F; split_ifs
  · exact h
  · exact min_le_min_right _ h

/-- `‖∑_{x=A}^{B} e(βx + c)‖ ≤ F(M, β)` whenever the interval has at most `M` points. -/
lemma lin_bound_F (β c : ℝ) (A B : ℤ) (M : ℝ) (hM : ((Icc A B).card : ℝ) ≤ M) :
    ‖∑ x ∈ Icc A B, e (β * x + c)‖ ≤ F M β := by
  have hshift : ∑ x ∈ Icc A B, e (β * x + c) = e c * ∑ x ∈ Icc A B, e (β * x) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [e_add, mul_comm]
  have htriv : ‖∑ x ∈ Icc A B, e (β * x + c)‖ ≤ M := by
    calc ‖∑ x ∈ Icc A B, e (β * x + c)‖ ≤ ∑ x ∈ Icc A B, ‖e (β * x + c)‖ := norm_sum_le _ _
      _ = (Icc A B).card := by simp [norm_e]
      _ ≤ M := hM
  unfold F
  split_ifs with h
  · exact htriv
  · refine le_min htriv ?_
    rw [hshift, norm_mul, norm_e, one_mul]
    exact lin_bound β A B (lt_of_le_of_ne (nd_nonneg β) (Ne.symm h))

/-! ### Weyl differencing (van der Corput) -/

/-- **Differencing.** `‖∑_{x=A}^{B} e(φ x)‖² ≤ ∑_{|h| ≤ L} ‖∑_y e(φ(y+h) − φ(y))‖`, the inner sum over
the `y` with `y, y + h ∈ [A, B]`. -/
lemma differencing (φ : ℤ → ℝ) (A B : ℤ) (L : ℕ) (hL : B - A ≤ L) :
    ‖∑ x ∈ Icc A B, e (φ x)‖ ^ 2 ≤ ∑ h ∈ Icc (-(L : ℤ)) L,
      ‖∑ y ∈ Icc (max A (A - h)) (min B (B - h)), e (φ (y + h) - φ y)‖ := by
  set I := Icc A B
  set S := ∑ x ∈ I, e (φ x)
  have hsq : ‖S‖ ^ 2 = ‖S * (starRingEnd ℂ) S‖ := by
    rw [norm_mul, Complex.norm_conj, sq]
  have hprod : S * (starRingEnd ℂ) S = ∑ p ∈ I ×ˢ I, e (φ p.1 - φ p.2) := by
    rw [map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← e_neg, ← e_add, sub_eq_add_neg]
  have hfib : ∑ p ∈ I ×ˢ I, e (φ p.1 - φ p.2) = ∑ h ∈ Icc (-(L : ℤ)) L,
      ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 - p.2 = h), e (φ p.1 - φ p.2) := by
    refine (sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 - p.2) ?_ _).symm
    intro p hp
    simp only [I, mem_product, mem_Icc] at hp
    simp only [mem_Icc]; omega
  have hinner : ∀ h, ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 - p.2 = h), e (φ p.1 - φ p.2) =
      ∑ y ∈ Icc (max A (A - h)) (min B (B - h)), e (φ (y + h) - φ y) := by
    intro h
    refine sum_nbij' (fun p => p.2) (fun y => (y + h, y)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [I, mem_filter, mem_product, mem_Icc] at hp
      simp only [mem_Icc]; omega
    · intro y hy
      simp only [mem_Icc] at hy
      simp only [I, mem_filter, mem_product, mem_Icc]; omega
    · intro p hp
      simp only [I, mem_filter, mem_product, mem_Icc] at hp
      ext <;> simp <;> omega
    · intro y _; rfl
    · intro p hp
      simp only [I, mem_filter, mem_product, mem_Icc] at hp
      have : p.1 = p.2 + h := by omega
      rw [this]
  rw [hsq, hprod, hfib]
  calc ‖∑ h ∈ Icc (-(L : ℤ)) L, ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 - p.2 = h),
        e (φ p.1 - φ p.2)‖
      ≤ ∑ h ∈ Icc (-(L : ℤ)) L, ‖∑ p ∈ (I ×ˢ I).filter (fun p => p.1 - p.2 = h),
        e (φ p.1 - φ p.2)‖ := norm_sum_le _ _
    _ = _ := sum_congr rfl fun h _ => by rw [hinner]

/-! ### The tetrahedral phase -/

/-- `P(x) = (x³ − x)/6`, the tetrahedral numbers (`P(x) = C(x+1, 3)`). -/
noncomputable def P (x : ℤ) : ℝ := ((x : ℝ) ^ 3 - x) / 6

/-- The Weyl sum `f(α) = ∑_{x=1}^{X} e(α·P(x))`. -/
noncomputable def f (α : ℝ) (X : ℕ) : ℂ := ∑ x ∈ Icc (1 : ℤ) X, e (α * P x)

/-- The second difference of `P` is linear: `Δ_k Δ_h P(y) = h·k·y + h·k·(h+k)/2`. -/
lemma second_diff (α : ℝ) (h k y : ℤ) :
    (α * P (y + k + h) - α * P (y + k)) - (α * P (y + h) - α * P y) =
      (α * h * k) * y + α * h * k * (h + k) / 2 := by
  unfold P; push_cast; ring

lemma card_Icc_le (A B : ℤ) (X : ℕ) (hA : 1 ≤ A) (hB : B ≤ X) : ((Icc A B).card : ℝ) ≤ X := by
  rw [Int.card_Icc]
  have : (B + 1 - A).toNat ≤ X := by omega
  exact_mod_cast this

/-- **Weyl after two differencings.** `‖f(α)‖⁴ ≤ (2X+1)·∑_{|h|,|k| ≤ X} F(X, α·h·k)`. -/
theorem weyl_diff (α : ℝ) (X : ℕ) :
    ‖f α X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X,
      F X (α * h * k) := by
  set φ : ℤ → ℝ := fun x => α * P x
  have h1 := differencing φ 1 X X (by omega)
  set T : ℤ → ℝ := fun h => ‖∑ y ∈ Icc (max 1 (1 - h)) (min (X : ℤ) (X - h)),
    e (φ (y + h) - φ y)‖
  -- second differencing on each inner sum
  have h2 : ∀ h ∈ Icc (-(X : ℤ)) X, T h ^ 2 ≤ ∑ k ∈ Icc (-(X : ℤ)) X, F X (α * h * k) := by
    intro h _
    set A := max 1 (1 - h)
    set B := min (X : ℤ) (X - h)
    have hd := differencing (fun y => φ (y + h) - φ y) A B X (by omega)
    refine le_trans hd (sum_le_sum fun k _ => ?_)
    have hc := card_Icc_le (max A (A - k)) (min B (B - k)) X (by omega) (by omega)
    have := lin_bound_F (α * h * k) (α * h * k * (h + k) / 2) (max A (A - k)) (min B (B - k))
      X hc
    have heq : ∑ y ∈ Icc (max A (A - k)) (min B (B - k)),
        e (φ (y + k + h) - φ (y + k) - (φ (y + h) - φ y)) =
        ∑ y ∈ Icc (max A (A - k)) (min B (B - k)),
        e (α * h * k * y + α * h * k * (h + k) / 2) :=
      sum_congr rfl fun y _ => by
        congr 1; simp only [φ]; linarith [second_diff α h k y]
    rw [heq]; exact this
  have hcard : ((Icc (-(X : ℤ)) X).card : ℝ) = 2 * X + 1 := by
    rw [Int.card_Icc]; push_cast
    have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
    rw [this]; push_cast; ring
  have hCS := sq_sum_le_card_mul_sum_sq (s := Icc (-(X : ℤ)) X) (f := T)
  have hT0 : ∀ h, 0 ≤ T h := fun h => norm_nonneg _
  calc ‖f α X‖ ^ 4 = (‖f α X‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ h ∈ Icc (-(X : ℤ)) X, T h) ^ 2 := by
        gcongr
        exact h1
    _ ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, T h ^ 2 := by rw [← hcard]; exact hCS
    _ ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X, F X (α * h * k) := by
        gcongr with h hh
        exact h2 h hh

/-! ### From pairs `(h, k)` to products `n = |h·k|` -/

lemma F_natAbs (M α : ℝ) (m : ℤ) : F M (α * m) = F M (α * (m.natAbs : ℝ)) := by
  have : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]
  rcases abs_choice (m : ℝ) with h | h
  · rw [h]
  · rw [h, show α * -(m : ℝ) = -(α * m) by ring, F_neg]

/-- Pairs `(h, k)` with `|h·k| = n ≥ 1`: at most `4·τ(n)` of them. -/
lemma fiber_card (X n : ℕ) (hn : 1 ≤ n) :
    (((Icc (-(X : ℤ)) X ×ˢ Icc (-(X : ℤ)) X).filter (fun p => (p.1 * p.2).natAbs = n)).card : ℝ)
      ≤ 4 * n.divisors.card := by
  set T := (Icc (-(X : ℤ)) X ×ˢ Icc (-(X : ℤ)) X).filter (fun p => (p.1 * p.2).natAbs = n)
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1.natAbs, (decide (p.1 < 0), decide (p.2 < 0)))) T := by
    intro p hp p' hp' he
    simp only [T, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hp'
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
    simp only [T, mem_filter, mem_product] at hp
    simp only [mem_product, Nat.mem_divisors, mem_univ, and_true]
    refine ⟨?_, by omega⟩
    rw [← hp.2, Int.natAbs_mul]; exact dvd_mul_right _ _
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_univ] at this
  simp only [Fintype.card_prod, Fintype.card_bool] at this
  have : (T.card : ℝ) ≤ (n.divisors.card * 4 : ℕ) := by exact_mod_cast this
  push_cast at this; linarith

/-- **Divisor step.** `∑_{|h|,|k| ≤ X} F(X, αhk) ≤ (4X+2)·X + 4D·∑_{n=1}^{X²} F(X, αn)`, where `D`
bounds the number of divisors of each `n ≤ X²`. -/
theorem double_sum_le (α : ℝ) (X : ℕ) (D : ℝ)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X, F X (α * h * k) ≤
      (4 * X + 2) * X + 4 * D * ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ)) := by
  set I := Icc (-(X : ℤ)) X
  set G : ℕ → ℝ := fun n => F X (α * (n : ℝ))
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hG0 : ∀ n, 0 ≤ G n := fun n => F_nonneg _ _ hX0
  have hstep1 : ∑ h ∈ I, ∑ k ∈ I, F X (α * h * k) = ∑ p ∈ I ×ˢ I, G (p.1 * p.2).natAbs := by
    rw [sum_product]
    refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    simp only [G]
    rw [← F_natAbs]; push_cast; ring_nf
  have hmaps : ∀ p ∈ I ×ˢ I, (p.1 * p.2).natAbs ∈ range (X ^ 2 + 1) := by
    intro p hp
    simp only [I, mem_product, mem_Icc] at hp
    simp only [mem_range]
    have h1 : p.1.natAbs ≤ X := by omega
    have h2 : p.2.natAbs ≤ X := by omega
    rw [Int.natAbs_mul]
    have := Nat.mul_le_mul h1 h2
    nlinarith
  have hstep2 : ∑ p ∈ I ×ˢ I, G (p.1 * p.2).natAbs = ∑ n ∈ range (X ^ 2 + 1),
      (((I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = n)).card : ℝ) * G n := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
  -- n = 0: pairs with h = 0 or k = 0
  have hzero : (((I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = 0)).card : ℝ) ≤ 4 * X + 2 := by
    have hsub : (I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = 0) ⊆
        ({0} ×ˢ I) ∪ (I ×ˢ {0}) := by
      intro p hp
      simp only [mem_filter, mem_product, Int.natAbs_eq_zero, mul_eq_zero] at hp
      simp only [mem_union, mem_product, mem_singleton]
      rcases hp.2 with h | h
      · left; exact ⟨h, hp.1.2⟩
      · right; exact ⟨hp.1.1, h⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le ({0} ×ˢ I) (I ×ˢ {0})
    rw [card_product, card_product, card_singleton, Int.card_Icc] at h2
    have h3 : ((((I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = 0)).card : ℕ) : ℝ) ≤
        ((1 * (↑X + 1 - -↑X : ℤ).toNat + (↑X + 1 - -↑X : ℤ).toNat * 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 h2
    have : ((↑X + 1 - -↑X : ℤ).toNat : ℝ) = 2 * X + 1 := by
      have : (↑X + 1 - -↑X : ℤ).toNat = 2 * X + 1 := by omega
      rw [this]; push_cast; ring
    push_cast at h3; rw [this] at h3; linarith
  rw [hstep1, hstep2, sum_range_succ']
  have hrest : ∑ n ∈ range (X ^ 2), (((I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = n + 1)).card
      : ℝ) * G (n + 1) ≤ 4 * D * ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hc := fiber_card X (n + 1) (by omega)
    have hd := hD n hn
    have hg := hG0 (n + 1)
    calc (((I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = n + 1)).card : ℝ) * G (n + 1)
        ≤ (4 * (n + 1).divisors.card) * G (n + 1) := mul_le_mul_of_nonneg_right hc hg
      _ ≤ (4 * D) * G (n + 1) := by gcongr
      _ = 4 * D * F X (α * ((n + 1 : ℕ) : ℝ)) := rfl
  have h0 : (((I ×ˢ I).filter (fun p => (p.1 * p.2).natAbs = 0)).card : ℝ) * G 0 ≤
      (4 * X + 2) * X := by
    calc _ ≤ (4 * X + 2) * G 0 := mul_le_mul_of_nonneg_right hzero (hG0 0)
      _ ≤ (4 * X + 2) * X := by gcongr; exact F_le _ _
  linarith

/-! ### Sums of `min(M, 1/‖αn‖)` when `α ≈ a/q` -/

/-- The weight after sorting points by distance: `M` near the integers, `q/(2(i−2))` beyond. -/
noncomputable def g (M : ℝ) (q i : ℕ) : ℝ := if i ≤ 2 then M else q / (2 * ((i : ℝ) - 2))

lemma g_nonneg (M : ℝ) (hM : 0 ≤ M) (q i : ℕ) : 0 ≤ g M q i := by
  unfold g; split_ifs with h
  · exact hM
  · have : (2 : ℝ) < i := by exact_mod_cast (by omega : 2 < i)
    positivity

lemma sum_g_le (M : ℝ) (hM : 0 ≤ M) (q : ℕ) :
    ∑ i ∈ range (q + 1), g M q i ≤ 3 * M + q / 2 * (1 + Real.log q) := by
  have hsplit : ∀ i, g M q i ≤ (if i ≤ 2 then M else 0) +
      (if 3 ≤ i then q / 2 * (1 / ((i - 3 : ℕ) + 1 : ℝ)) else 0) := by
    intro i
    unfold g
    split_ifs with h1 h2 <;> try omega
    · simp
    · simp only [zero_add]
      have : ((i - 3 : ℕ) : ℝ) + 1 = (i : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; field_simp; rfl
  have h1 : ∑ i ∈ range (q + 1), (if i ≤ 2 then M else 0) ≤ 3 * M := by
    rw [← sum_filter]
    have : (range (q + 1)).filter (· ≤ 2) ⊆ range 3 := by
      intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
    calc ∑ i ∈ (range (q + 1)).filter (· ≤ 2), M ≤ ∑ i ∈ range 3, M :=
          sum_le_sum_of_subset_of_nonneg this fun _ _ _ => hM
      _ = 3 * M := by simp
  have h2 : ∑ i ∈ range (q + 1), (if 3 ≤ i then q / 2 * (1 / ((i - 3 : ℕ) + 1 : ℝ)) else 0) ≤
      q / 2 * (1 + Real.log q) := by
    rw [← sum_filter]
    have hle : ∑ i ∈ (range (q + 1)).filter (3 ≤ ·), (q : ℝ) / 2 * (1 / ((i - 3 : ℕ) + 1 : ℝ)) ≤
        ∑ m ∈ range q, (q : ℝ) / 2 * (1 / ((m : ℕ) + 1 : ℝ)) := by
      have := sum_image (s := (range (q + 1)).filter (3 ≤ ·)) (g := fun i => i - 3)
        (f := fun m : ℕ => (q : ℝ) / 2 * (1 / ((m : ℕ) + 1 : ℝ)))
        (fun a ha b hb h => by
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb; simp at h; omega)
      rw [← this]
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm; simp only [mem_image, mem_filter, mem_range] at hm ⊢; omega
      · intro _ _ _; positivity
    have hh : ∑ m ∈ range q, (q : ℝ) / 2 * (1 / ((m : ℕ) + 1 : ℝ)) = q / 2 * (harmonic q : ℝ) := by
      rw [← mul_sum]; congr 1; simp [harmonic]
    have hlog := harmonic_le_one_add_log q
    have hq0 : (0 : ℝ) ≤ q / 2 := by positivity
    calc _ ≤ _ := hle
      _ = q / 2 * (harmonic q : ℝ) := hh
      _ ≤ q / 2 * (1 + Real.log q) := mul_le_mul_of_nonneg_left hlog hq0
  calc ∑ i ∈ range (q + 1), g M q i ≤ ∑ i ∈ range (q + 1), ((if i ≤ 2 then M else 0) +
        (if 3 ≤ i then q / 2 * (1 / ((i - 3 : ℕ) + 1 : ℝ)) else 0)) := sum_le_sum fun i _ => hsplit i
    _ = _ := sum_add_distrib
    _ ≤ 3 * M + q / 2 * (1 + Real.log q) := add_le_add h1 h2

/-- **One block of `q` consecutive `n`.** If `|α − a/q| ≤ 1/q²` with `gcd(a, q) = 1`, then
`∑_{r<q} F(M, α(n₀ + r)) ≤ 6M + q·(1 + log q)`. -/
theorem block_bound (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (M : ℝ) (hM : 0 ≤ M) (n₀ : ℤ) :
    ∑ r ∈ range q, F M (α * ((n₀ + r : ℤ) : ℝ)) ≤ 6 * M + q * (1 + Real.log q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set θ := α - a / q with hθ
  set c : ℝ := q * α * n₀ with hc
  set c₀ : ℤ := ⌊c⌋ with hc₀
  let J : ℕ → ℕ := fun r => ((c₀ + a * r) % (q : ℤ)).toNat
  have hJlt : ∀ r, J r < q := by
    intro r
    have h1 := Int.emod_nonneg (c₀ + a * r) hqz.ne'
    have h2 := Int.emod_lt_of_pos (c₀ + a * r) hqz
    simp only [J]; omega
  -- distance bound: q·nd ≥ min(j, q − j) − 2
  have hdist : ∀ r ∈ range q, (min (J r) (q - J r) : ℕ) - (2 : ℝ) ≤
      q * nd (α * ((n₀ + r : ℤ) : ℝ)) := by
    intro r hr
    have hrq : r < q := mem_range.mp hr
    obtain ⟨k, hk⟩ := nd_eq_abs (α * ((n₀ + r : ℤ) : ℝ))
    rw [hk]
    set x : ℤ := c₀ + a * r
    set j : ℤ := x % q
    set m : ℤ := x / q - k
    have hxj : x = j + q * (x / q) := by have := Int.mul_ediv_add_emod x q; simp only [j]; linarith
    have hj0 : 0 ≤ j := Int.emod_nonneg _ hqz.ne'
    have hjq : j < q := Int.emod_lt_of_pos _ hqz
    have hJr : J r = (x % (q : ℤ)).toNat := rfl
    have hJ : (J r : ℤ) = j := by rw [hJr]; simp only [j]; omega
    -- the integer part: |j + q·m| ≥ min(j, q − j)
    have hJq := hJlt r
    have hw : ((min (J r) (q - J r) : ℕ) : ℤ) ≤ |j + q * m| := by
      rcases le_or_gt 0 m with hm | hm
      · have : 0 ≤ (q : ℤ) * m := mul_nonneg hqz.le hm
        rw [abs_of_nonneg (by omega)]; omega
      · have : (q : ℤ) * m ≤ -q := by nlinarith
        rw [abs_of_neg (by omega)]; omega
    -- the real part
    have hfr : 0 ≤ c - c₀ ∧ c - c₀ < 1 :=
      ⟨by linarith [Int.floor_le c], by linarith [Int.lt_floor_add_one c]⟩
    have hε : |q * θ * r| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hqr, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r)]
      have hr' : (r : ℝ) < q := by exact_mod_cast hrq
      have hθ' : |θ| ≤ 1 / (q : ℝ) ^ 2 := hα
      calc (q : ℝ) * |θ| * r ≤ q * (1 / q ^ 2) * r := by gcongr
        _ < q * (1 / q ^ 2) * q := by gcongr
        _ = 1 := by field_simp
    have hkey : (q : ℝ) * (α * ((n₀ + r : ℤ) : ℝ) - k) =
        ((j + q * m : ℤ) : ℝ) + (c - c₀) + q * θ * r := by
      have hx1 : (x : ℝ) = (j : ℝ) + q * ((x / q : ℤ) : ℝ) := by exact_mod_cast hxj
      have hx2 : (x : ℝ) = (c₀ : ℝ) + a * r := by simp only [x]; push_cast; ring
      have hm : (m : ℝ) = ((x / q : ℤ) : ℝ) - k := by simp only [m]; push_cast; ring
      have hqa : (q : ℝ) * ((a : ℝ) / q) = a := by field_simp
      push_cast
      rw [hm, hc, hθ]
      linear_combination hx1 - hx2 + (r : ℝ) * hqa
    have hw' : ((min (J r) (q - J r) : ℕ) : ℝ) ≤ |((j + q * m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      have := hw
      exact_mod_cast this
    have : (q : ℝ) * |α * ((n₀ + r : ℤ) : ℝ) - k| = |(q : ℝ) * (α * ((n₀ + r : ℤ) : ℝ) - k)| := by
      rw [abs_mul, abs_of_pos hqr]
    rw [this, hkey]
    have t1 := abs_add_three ((j + q * m : ℤ) : ℝ) (c - c₀) (q * θ * r)
    have t2 := abs_sub_abs_le_abs_sub ((j + q * m : ℤ) : ℝ) (-((c - c₀) + q * θ * r))
    have t3 : |c - c₀| < 1 := by rw [abs_of_nonneg hfr.1]; exact hfr.2
    have t4 := abs_add_le (c - c₀) (q * θ * r)
    rw [abs_neg] at t2
    have : ((j + q * m : ℤ) : ℝ) - -((c - c₀) + q * θ * r) =
        ((j + q * m : ℤ) : ℝ) + (c - c₀) + q * θ * r := by ring
    rw [this] at t2
    linarith
  -- each term is at most g(min(j, q − j)) ≤ g(j) + g(q − j)
  have hterm : ∀ r ∈ range q, F M (α * ((n₀ + r : ℤ) : ℝ)) ≤ g M q (J r) + g M q (q - J r) := by
    intro r hr
    set i := min (J r) (q - J r)
    have hFi : F M (α * ((n₀ + r : ℤ) : ℝ)) ≤ g M q i := by
      unfold g
      split_ifs with hi
      · exact F_le _ _
      · have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast (by omega : 3 ≤ i)
        have hd := hdist r hr
        have : ((i : ℕ) : ℝ) - 2 = ((i : ℝ) - 2) := rfl
        have hpos : 0 < ((i : ℝ) - 2) / q := by apply div_pos <;> linarith
        have hle : ((i : ℝ) - 2) / q ≤ nd (α * ((n₀ + r : ℤ) : ℝ)) := by
          rw [div_le_iff₀ hqr]; linarith
        have := F_le_of_nd M _ _ hpos hle
        calc _ ≤ 1 / (2 * (((i : ℝ) - 2) / q)) := this
          _ = q / (2 * ((i : ℝ) - 2)) := by field_simp
    have hg1 := g_nonneg M hM q (J r)
    have hg2 := g_nonneg M hM q (q - J r)
    rcases min_choice (J r) (q - J r) with h | h
    · rw [show i = J r from h] at hFi; linarith
    · rw [show i = q - J r from h] at hFi; linarith
  -- r ↦ J r is injective on range q
  have hinj : Set.InjOn J (range q : Set ℕ) := by
    intro r₁ h₁ r₂ h₂ he
    simp only [coe_range, Set.mem_Iio] at h₁ h₂
    have he' : (c₀ + a * r₁) % (q : ℤ) = (c₀ + a * r₂) % q := by
      have a1 := Int.emod_nonneg (c₀ + a * r₁) hqz.ne'
      have a2 := Int.emod_nonneg (c₀ + a * r₂) hqz.ne'
      simp only [J] at he; omega
    have hdvd : (q : ℤ) ∣ a * ((r₁ : ℤ) - r₂) := by
      have := Int.ModEq.dvd he'.symm
      rw [show c₀ + a * (r₁ : ℤ) - (c₀ + a * r₂) = a * ((r₁ : ℤ) - r₂) by ring] at this
      exact this
    have hd2 : (q : ℤ) ∣ (r₁ : ℤ) - r₂ := hcop.symm.dvd_of_dvd_mul_left hdvd
    obtain ⟨t, ht⟩ := hd2
    have : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (q : ℤ) * t ≤ -q := by nlinarith
        omega
      · have : (q : ℤ) ≤ q * t := by nlinarith
        omega
    rw [this, mul_zero] at ht
    omega
  have himg : (range q).image J ⊆ range q := by
    intro j hj; simp only [mem_image] at hj; obtain ⟨r, _, rfl⟩ := hj; exact mem_range.mpr (hJlt r)
  have hsumJ : ∀ G : ℕ → ℝ, (∀ i, 0 ≤ G i) → ∑ r ∈ range q, G (J r) ≤ ∑ j ∈ range q, G j := by
    intro G hG
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hG _
  have hrefl : ∑ j ∈ range q, g M q (q - j) ≤ ∑ i ∈ range (q + 1), g M q i := by
    have := sum_image (s := range q) (g := fun j => q - j) (f := g M q)
      (fun a ha b hb h => by simp only [coe_range, Set.mem_Iio] at ha hb; simp at h; omega)
    rw [← this]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [mem_image, mem_range] at hi ⊢; omega
    · intro _ _ _; exact g_nonneg M hM q _
  have hfwd : ∑ j ∈ range q, g M q j ≤ ∑ i ∈ range (q + 1), g M q i :=
    sum_le_sum_of_subset_of_nonneg (by intro i; simp only [mem_range]; omega)
      fun _ _ _ => g_nonneg M hM q _
  have hS := sum_g_le M hM q
  calc ∑ r ∈ range q, F M (α * ((n₀ + r : ℤ) : ℝ))
      ≤ ∑ r ∈ range q, (g M q (J r) + g M q (q - J r)) := sum_le_sum hterm
    _ = ∑ r ∈ range q, g M q (J r) + ∑ r ∈ range q, g M q (q - J r) := sum_add_distrib
    _ ≤ ∑ j ∈ range q, g M q j + ∑ j ∈ range q, g M q (q - j) :=
        add_le_add (hsumJ _ (g_nonneg M hM q))
          (hsumJ (fun j => g M q (q - j)) (fun _ => g_nonneg M hM q _))
    _ ≤ 6 * M + q * (1 + Real.log q) := by linarith

/-- **Sum of minima.** If `|α − a/q| ≤ 1/q²` with `gcd(a, q) = 1`, then
`∑_{n=1}^{N} F(M, αn) ≤ (N/q + 1)·(6M + q·(1 + log q))`. -/
theorem min_sum (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (M : ℝ) (hM : 0 ≤ M) (N : ℕ) :
    ∑ n ∈ range N, F M (α * ((n + 1 : ℕ) : ℝ)) ≤
      ((N : ℝ) / q + 1) * (6 * M + q * (1 + Real.log q)) := by
  set B := N / q + 1
  set K := 6 * M + q * (1 + Real.log q)
  set G : ℕ → ℝ := fun n => F M (α * ((n + 1 : ℕ) : ℝ))
  have hG0 : ∀ n, 0 ≤ G n := fun n => F_nonneg _ _ hM
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * q + p.2) ((range B ×ˢ range q : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := by
    intro p hp p' hp' he
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
    simp only at he
    have h1 : (p.2 + p.1 * q) / q = p.1 := by
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hp.2, zero_add]
    have h2 : (p'.2 + p'.1 * q) / q = p'.1 := by
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hp'.2, zero_add]
    have h3 : (p.2 + p.1 * q) % q = p.2 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    have h4 : (p'.2 + p'.1 * q) % q = p'.2 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp'.2]
    have e : p.2 + p.1 * q = p'.2 + p'.1 * q := by omega
    exact Prod.ext (by rw [← h1, ← h2, e]) (by rw [← h3, ← h4, e])
  have hcover : range N ⊆ (range B ×ˢ range q).image (fun p : ℕ × ℕ => p.1 * q + p.2) := by
    intro n hn
    simp only [mem_range] at hn
    simp only [mem_image, mem_product, mem_range]
    refine ⟨(n / q, n % q), ⟨?_, Nat.mod_lt _ hq⟩, Nat.div_add_mod' n q⟩
    have : n / q ≤ N / q := Nat.div_le_div_right hn.le
    omega
  have hblock : ∀ b, ∑ r ∈ range q, G (b * q + r) ≤ K := by
    intro b
    have := block_bound α a q hq hcop hα M hM ((b * q + 1 : ℕ) : ℤ)
    convert this using 2 with r _
    simp only [G]
    congr 2
    push_cast; ring
  calc ∑ n ∈ range N, G n
      ≤ ∑ n ∈ (range B ×ˢ range q).image (fun p : ℕ × ℕ => p.1 * q + p.2), G n :=
        sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => hG0 _
    _ = ∑ p ∈ range B ×ˢ range q, G (p.1 * q + p.2) := sum_image hinj
    _ = ∑ b ∈ range B, ∑ r ∈ range q, G (b * q + r) := sum_product _ _ _
    _ ≤ ∑ b ∈ range B, K := sum_le_sum fun b _ => hblock b
    _ = B * K := by simp
    _ ≤ ((N : ℝ) / q + 1) * K := by
        have hK : 0 ≤ K := by
          have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
          positivity
        apply mul_le_mul_of_nonneg_right _ hK
        simp only [B]; push_cast
        linarith [Nat.cast_div_le (m := N) (n := q) (α := ℝ)]

/-! ### Weyl's inequality -/

/-- **Weyl's inequality for tetrahedral numbers.** Let `f(α) = ∑_{x=1}^{X} e(α·(x³ − x)/6)`. If
`|α − a/q| ≤ 1/q²` with `gcd(a, q) = 1`, and every `n ≤ X²` has at most `D` divisors, then

  `|f(α)|⁴ ≤ (2X+1)·[(4X+2)·X + 4D·(X²/q + 1)·(6X + q·(1 + log q))]`.

In the usual form: `|f(α)|⁴ ≪ X⁴·D·log q·(1/q + 1/X + q/X³)`. -/
theorem weyl_inequality (α : ℝ) (X q : ℕ) (a : ℤ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ n ∈ range (X ^ 2), ((n + 1).divisors.card : ℝ) ≤ D) :
    ‖f α X‖ ^ 4 ≤ (2 * X + 1) * ((4 * X + 2) * X +
      4 * D * (((X : ℝ) ^ 2 / q + 1) * (6 * X + q * (1 + Real.log q)))) := by
  have h1 := weyl_diff α X
  have h2 := double_sum_le α X D hD
  have h3 := min_sum α a q hq hcop hα X (Nat.cast_nonneg X) (X ^ 2)
  push_cast at h3
  have hX : (0 : ℝ) ≤ 2 * X + 1 := by positivity
  calc ‖f α X‖ ^ 4 ≤ (2 * X + 1) * ∑ h ∈ Icc (-(X : ℤ)) X, ∑ k ∈ Icc (-(X : ℤ)) X,
        F X (α * h * k) := h1
    _ ≤ (2 * X + 1) * ((4 * X + 2) * X +
        4 * D * ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hX
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hX
        have : (0 : ℝ) ≤ 4 * D := by positivity
        have h3' : ∑ n ∈ range (X ^ 2), F X (α * ((n + 1 : ℕ) : ℝ)) ≤
            ((X : ℝ) ^ 2 / q + 1) * (6 * X + q * (1 + Real.log q)) := by
          convert h3 using 3; push_cast; ring_nf
        nlinarith [mul_le_mul_of_nonneg_left h3' this]

end Weyl

#print axioms Weyl.weyl_inequality
