import Proofs.Minor

/-!
# Major arcs, first step: the Weyl sum at a rational point

Milestone (d) of the circle method, part 1. At `α = a/q` the phases `e(a·Q(x)/q)` depend only
on `x mod 6q`, so the Weyl sum is `X` times the **complete exponential sum**

  S(q, a) = (1/(6q)) · ∑_{r < 6q} e(a·Q(r)/q),

up to an error of at most `6q`:

  |f(a/q) − X·S(q, a)| ≤ 6q.

The complete sums `S(q, a)` are what build the singular series.
-/

namespace Weyl

open Complex Finset

/-- `Q(x) ≡ Q(x mod 6q) (mod q)`. -/
lemma Q_mod_period (q : ℕ) (hq : 0 < q) (x : ℤ) :
    (q : ℤ) ∣ Q x - Q (x % (6 * q)) := by
  set r := x % (6 * q)
  set t := x / (6 * q)
  have hx : x = r + 6 * q * t := by
    have := Int.mul_ediv_add_emod x (6 * q); simp only [r, t]; linarith
  have h1 := six_Q x
  have h2 := six_Q r
  refine ⟨3 * r ^ 2 * t + 18 * r * q * t ^ 2 + 36 * q ^ 2 * t ^ 3 - t, ?_⟩
  have : 6 * (Q x - Q r) = 6 * ((q : ℤ) * (3 * r ^ 2 * t + 18 * r * q * t ^ 2 +
      36 * q ^ 2 * t ^ 3 - t)) := by
    rw [mul_sub, h1, h2, hx]; ring
  linarith

/-- The phase `e(a·Q(x)/q)` only depends on `x mod 6q`. -/
lemma e_period (q : ℕ) (hq : 0 < q) (a x : ℤ) :
    e ((a : ℝ) / q * (Q x : ℝ)) = e ((a : ℝ) / q * (Q (x % (6 * q)) : ℝ)) := by
  obtain ⟨m, hm⟩ := Q_mod_period q hq x
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have : (a : ℝ) / q * (Q x : ℝ) = (a : ℝ) / q * (Q (x % (6 * q)) : ℝ) + ((a * m : ℤ) : ℝ) := by
    have hm' : (Q x : ℝ) = Q (x % (6 * q)) + q * m := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hm; push_cast at this; linarith
    rw [hm']; push_cast; (try field_simp)
  rw [this, e_add]
  have h1 : e ((a * m : ℤ) : ℝ) = 1 := (e_eq_one_iff _).mpr ⟨a * m, rfl⟩
  rw [h1, mul_one]

/-- The complete exponential sum `S(q, a) = (1/(6q))·∑_{r<6q} e(a·Q(r)/q)`. -/
noncomputable def Scomp (q : ℕ) (a : ℤ) : ℂ :=
  (1 / (6 * q : ℂ)) * ∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ))

/-- Integers in `[1, X]` in a residue class mod `M`: between `X/M − 1` and `X/M + 1`. -/
lemma cntZ_bounds (X M : ℕ) (hM : 0 < M) (v : ℤ) :
    |(#{x ∈ I X | x ≡ v [ZMOD M]} : ℝ) - X / M| ≤ 1 := by
  have hI : I X = Ico 1 ((X : ℤ) + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  have h := Int.Ico_filter_modEq_card 1 ((X : ℤ) + 1) (r := M) (by exact_mod_cast hM) v
  rw [hI]
  set c := #{x ∈ Ico 1 ((X : ℤ) + 1) | x ≡ v [ZMOD M]}
  set s : ℚ := ((((X : ℤ) + 1 : ℤ) : ℚ) - v) / ((M : ℤ) : ℚ)
  set t : ℚ := (((1 : ℤ) : ℚ) - v) / ((M : ℤ) : ℚ)
  have hst : s - t = (X : ℚ) / M := by simp only [s, t]; push_cast; field_simp; ring
  have h1 := Int.ceil_lt_add_one s
  have h2 := Int.le_ceil s
  have h3 := Int.ceil_lt_add_one t
  have h4 := Int.le_ceil t
  have hc : (c : ℚ) = ((max (⌈s⌉ - ⌈t⌉) 0 : ℤ) : ℚ) := by exact_mod_cast h
  have hXM : (0 : ℚ) ≤ X / M := by positivity
  have up : (c : ℚ) ≤ X / M + 1 := by
    rw [hc]; push_cast; exact max_le (by linarith) (by linarith)
  have lo : (X : ℚ) / M - 1 ≤ c := by
    rw [hc]; push_cast; exact le_trans (by linarith) (le_max_left _ _)
  have up' : ((c : ℚ) : ℝ) ≤ (((X / M + 1 : ℚ)) : ℝ) := by exact_mod_cast up
  have lo' : (((X / M - 1 : ℚ)) : ℝ) ≤ ((c : ℚ) : ℝ) := by exact_mod_cast lo
  push_cast at up' lo'
  rw [abs_le]; constructor <;> linarith

/-- **The Weyl sum at a rational point.** `|f(a/q) − X·S(q, a)| ≤ 6q`. -/
theorem f_rational (X q : ℕ) (hq : 0 < q) (a : ℤ) :
    ‖fQ ((a : ℝ) / q) X - (X : ℂ) * Scomp q a‖ ≤ 6 * q := by
  have hM : 0 < 6 * q := by omega
  set M := 6 * q
  -- group x by its residue mod 6q
  have hmaps : ∀ x ∈ I X, (x % (M : ℤ)).toNat ∈ range M := by
    intro x _
    have h1 := Int.emod_nonneg x (show (M : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < M by omega)
    simp only [mem_range]; omega
  have hf : fQ ((a : ℝ) / q) X = ∑ r ∈ range M,
      (#{x ∈ I X | x ≡ (r : ℤ) [ZMOD M]} : ℂ) * e ((a : ℝ) / q * (Q r : ℝ)) := by
    rw [fQ, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun r hr => ?_
    have hrM := mem_range.mp hr
    rw [sum_congr rfl fun x hx => by
      rw [e_period q hq a x, show x % (6 * (q : ℤ)) = r by
        have := (mem_filter.mp hx).2
        have h1 := Int.emod_nonneg x (show (M : ℤ) ≠ 0 by omega)
        simp only [M] at this h1; push_cast at this h1 ⊢; omega]]
    have hset : {x ∈ I X | (x % (M : ℤ)).toNat = r} = {x ∈ I X | x ≡ (r : ℤ) [ZMOD M]} := by
      apply filter_congr
      intro x _
      have h1 := Int.emod_nonneg x (show (M : ℤ) ≠ 0 by omega)
      have hr' : (r : ℤ) % M = r := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.ModEq, hr']; omega
    rw [sum_const, nsmul_eq_mul, hset]
  have hS : (X : ℂ) * Scomp q a = ∑ r ∈ range M, ((X : ℂ) / M) * e ((a : ℝ) / q * (Q r : ℝ)) := by
    rw [Scomp, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [M]; push_cast; field_simp
  rw [hf, hS, ← sum_sub_distrib]
  calc ‖∑ r ∈ range M, ((#{x ∈ I X | x ≡ (r : ℤ) [ZMOD M]} : ℂ) * e ((a : ℝ) / q * (Q r : ℝ)) -
        (X : ℂ) / M * e ((a : ℝ) / q * (Q r : ℝ)))‖
      ≤ ∑ r ∈ range M, ‖(#{x ∈ I X | x ≡ (r : ℤ) [ZMOD M]} : ℂ) * e ((a : ℝ) / q * (Q r : ℝ)) -
        (X : ℂ) / M * e ((a : ℝ) / q * (Q r : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range M, (1 : ℝ) := by
        refine sum_le_sum fun r _ => ?_
        rw [← sub_mul, norm_mul, norm_e, mul_one]
        have := cntZ_bounds X M hM r
        have e1 : ((#{x ∈ I X | x ≡ (r : ℤ) [ZMOD M]} : ℂ) - (X : ℂ) / M) =
            (((#{x ∈ I X | x ≡ (r : ℤ) [ZMOD M]} : ℝ) - X / M : ℝ) : ℂ) := by push_cast; ring
        rw [e1, Complex.norm_real, Real.norm_eq_abs]
        exact this
    _ = 6 * q := by simp [M]

/-! ### Near a rational point: `f(a/q + β) ≈ S(q, a)·v(β)` -/

/-- `‖e(s) − e(t)‖ ≤ 2π|s − t|`. -/
lemma norm_e_sub_le (s t : ℝ) : ‖e s - e t‖ ≤ 2 * Real.pi * |s - t| := by
  have h : e s - e t = e t * (e (s - t) - 1) := by
    rw [mul_sub, ← e_add, mul_one]; ring_nf
  rw [h, norm_mul, norm_e, one_mul, e]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (s - t))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
  exact this

/-- For `0 ≤ y, y' < L`: `|Q(y) − Q(y')| ≤ |y − y'|·L²/2`. -/
lemma Q_diff_le (y y' : ℤ) (L : ℕ) (h1 : 0 ≤ y) (h2 : y < L) (h3 : 0 ≤ y') (h4 : y' < L) :
    |(Q y : ℝ) - Q y'| ≤ |(y : ℝ) - y'| * (L : ℝ) ^ 2 / 2 := by
  have e := six_Q_sub y y'
  have e' : 6 * ((Q y : ℝ) - Q y') = ((y : ℝ) - y') * ((y : ℝ) ^ 2 + y * y' + (y' : ℝ) ^ 2 - 1) := by
    exact_mod_cast e
  have hy : (y : ℝ) < L := by exact_mod_cast h2
  have hy' : (y' : ℝ) < L := by exact_mod_cast h4
  have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast h1
  have hy0' : (0 : ℝ) ≤ y' := by exact_mod_cast h3
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  have hb : |(y : ℝ) ^ 2 + y * y' + (y' : ℝ) ^ 2 - 1| ≤ 3 * (L : ℝ) ^ 2 := by
    rw [abs_le]; constructor
    · nlinarith [mul_nonneg hy0 hy0', sq_nonneg (y : ℝ), sq_nonneg (y' : ℝ)]
    · nlinarith [mul_nonneg hy0 hy0']
  have : 6 * |(Q y : ℝ) - Q y'| ≤ |(y : ℝ) - y'| * (3 * (L : ℝ) ^ 2) := by
    rw [← abs_of_pos (show (0 : ℝ) < 6 by norm_num), ← abs_mul, e', abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  linarith

/-- The Weyl sum over `0 ≤ x < L`. -/
noncomputable def FL (α : ℝ) (L : ℕ) : ℂ := ∑ x ∈ range L, e (α * (Q x : ℝ))

/-- **Block approximation.** With `M = 6q` and `L = M·T`:
`‖F_L(a/q + β) − S(q, a)·F_L(β)‖ ≤ π·|β|·M·L³`. -/
lemma block_approx (q T : ℕ) (hq : 0 < q) (a : ℤ) (β : ℝ) :
    ‖FL ((a : ℝ) / q + β) (6 * q * T) - Scomp q a * FL β (6 * q * T)‖ ≤
      Real.pi * |β| * (6 * q) * ((6 * q * T : ℕ) : ℝ) ^ 3 := by
  set M := 6 * q with hMd
  have hM : 0 < M := by omega
  set L := M * T
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  -- split into blocks
  have hsplit : ∀ h : ℕ → ℂ, ∑ x ∈ range L, h x = ∑ t ∈ range T, ∑ r ∈ range M, h (M * t + r) := by
    intro h
    simp only [L]
    induction T with
    | zero => simp
    | succ T ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
  set g : ℕ → ℂ := fun x => e (β * (Q x : ℝ))
  have hper : ∀ t r : ℕ, r < M → e (((a : ℝ) / q + β) * (Q ((M * t + r : ℕ) : ℤ) : ℝ)) =
      e ((a : ℝ) / q * (Q r : ℝ)) * g (M * t + r) := by
    intro t r hr
    rw [add_mul, e_add, e_period q hq a]
    congr 2
    have : ((M * t + r : ℕ) : ℤ) % (6 * (q : ℤ)) = r := by
      push_cast; rw [hMd]; push_cast
      rw [show 6 * (q : ℤ) * t + r = r + 6 * q * t by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
    rw [this]
  have hdiff : FL ((a : ℝ) / q + β) L - Scomp q a * FL β L = ∑ t ∈ range T, ∑ r ∈ range M,
      e ((a : ℝ) / q * (Q r : ℝ)) * (g (M * t + r) - (1 / (M : ℂ)) *
        ∑ r' ∈ range M, g (M * t + r')) := by
    have A : FL ((a : ℝ) / q + β) L = ∑ t ∈ range T, ∑ r ∈ range M,
        e ((a : ℝ) / q * (Q r : ℝ)) * g (M * t + r) := by
      rw [FL, hsplit]
      exact sum_congr rfl fun t _ => sum_congr rfl fun r hr => by
        simpa using hper t r (mem_range.mp hr)
    have B : Scomp q a * FL β L = ∑ t ∈ range T, ∑ r ∈ range M,
        e ((a : ℝ) / q * (Q r : ℝ)) * ((1 / (M : ℂ)) * ∑ r' ∈ range M, g (M * t + r')) := by
      rw [Scomp, FL, hsplit]
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      conv_lhs => rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      simp only [M, g]; push_cast; ring
    rw [A, B, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [hdiff]
  have hterm : ∀ t ∈ range T, ∀ r ∈ range M, ‖e ((a : ℝ) / q * (Q r : ℝ)) * (g (M * t + r) -
      (1 / (M : ℂ)) * ∑ r' ∈ range M, g (M * t + r'))‖ ≤
      Real.pi * |β| * M * (L : ℝ) ^ 2 := by
    intro t ht r hr
    rw [norm_mul, norm_e, one_mul]
    have hrM := mem_range.mp hr
    have htT := mem_range.mp ht
    have hsub : g (M * t + r) - (1 / (M : ℂ)) * ∑ r' ∈ range M, g (M * t + r') =
        (1 / (M : ℂ)) * ∑ r' ∈ range M, (g (M * t + r) - g (M * t + r')) := by
      have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
        one_div_mul_cancel hM0, one_mul]
    rw [hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hb : ∀ r' ∈ range M, ‖g (M * t + r) - g (M * t + r')‖ ≤ Real.pi * |β| * M * (L : ℝ) ^ 2 := by
      intro r' hr'
      have hr'M := mem_range.mp hr'
      refine le_trans (norm_e_sub_le _ _) ?_
      have hL1 : M * t + r < L := by
        simp only [L]; nlinarith
      have hL2 : M * t + r' < L := by
        simp only [L]; nlinarith
      have hq := Q_diff_le ((M * t + r : ℕ) : ℤ) ((M * t + r' : ℕ) : ℤ) L (by positivity)
        (by exact_mod_cast hL1) (by positivity) (by exact_mod_cast hL2)
      have hd : |(((M * t + r : ℕ) : ℤ) : ℝ) - (((M * t + r' : ℕ) : ℤ) : ℝ)| ≤ M := by
        push_cast; rw [abs_le]; constructor
        · have : (r' : ℝ) < M := by exact_mod_cast hr'M
          linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
        · have : (r : ℝ) < M := by exact_mod_cast hrM
          linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
      rw [← mul_sub, abs_mul]
      calc 2 * Real.pi * (|β| * |(Q ((M * t + r : ℕ) : ℤ) : ℝ) - Q ((M * t + r' : ℕ) : ℤ)|)
          ≤ 2 * Real.pi * (|β| * (M * (L : ℝ) ^ 2 / 2)) := by
            gcongr
            exact le_trans hq (by gcongr)
        _ = Real.pi * |β| * M * (L : ℝ) ^ 2 := by ring
    calc 1 / (M : ℝ) * ‖∑ r' ∈ range M, (g (M * t + r) - g (M * t + r'))‖
        ≤ 1 / (M : ℝ) * ∑ r' ∈ range M, ‖g (M * t + r) - g (M * t + r')‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ 1 / (M : ℝ) * ∑ _r' ∈ range M, Real.pi * |β| * M * (L : ℝ) ^ 2 := by
          gcongr with r' hr'; exact hb r' hr'
      _ = Real.pi * |β| * M * (L : ℝ) ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  calc ‖∑ t ∈ range T, ∑ r ∈ range M, e ((a : ℝ) / q * (Q r : ℝ)) * (g (M * t + r) -
        (1 / (M : ℂ)) * ∑ r' ∈ range M, g (M * t + r'))‖
      ≤ ∑ t ∈ range T, ∑ r ∈ range M, ‖e ((a : ℝ) / q * (Q r : ℝ)) * (g (M * t + r) -
        (1 / (M : ℂ)) * ∑ r' ∈ range M, g (M * t + r'))‖ :=
        le_trans (norm_sum_le _ _) (sum_le_sum fun t _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ range T, ∑ r ∈ range M, Real.pi * |β| * M * (L : ℝ) ^ 2 :=
        sum_le_sum fun t ht => sum_le_sum fun r hr => hterm t ht r hr
    _ = Real.pi * |β| * (6 * q) * ((L : ℕ) : ℝ) ^ 3 := by
        simp only [sum_const, card_range, nsmul_eq_mul, L, M]; push_cast; ring

lemma norm_Scomp_le (q : ℕ) (hq : 0 < q) (a : ℤ) : ‖Scomp q a‖ ≤ 1 := by
  rw [Scomp, norm_mul]
  have h1 : ‖∑ r ∈ range (6 * q), e ((a : ℝ) / q * (Q r : ℝ))‖ ≤ 6 * q := by
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_e]
  have h2 : ‖(1 / (6 * q : ℂ))‖ = 1 / (6 * q) := by
    rw [norm_div, norm_one]; norm_cast
  rw [h2]
  have hq' : (0 : ℝ) < 6 * q := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_one hq']; exact h1

/-- `F_L` versus `f` over `[1, X]`: they differ by at most `L − X` terms. -/
lemma FL_sub_fQ (α : ℝ) (X L : ℕ) (hL : X + 1 ≤ L) : ‖FL α L - fQ α X‖ ≤ L - X := by
  have hf : fQ α X = ∑ k ∈ range X, e (α * (Q ((k + 1 : ℕ) : ℤ) : ℝ)) := by
    rw [fQ, show I X = Icc (1 : ℤ) X from rfl, Icc_eq_image,
      sum_image (fun a _ b _ h => by simpa using h)]
    have : ((X : ℤ) + 1 - 1).toNat = X := by omega
    rw [this]
    exact sum_congr rfl fun k _ => by push_cast; ring_nf
  obtain ⟨d, rfl⟩ : ∃ d, L = X + 1 + d := ⟨L - (X + 1), by omega⟩
  rw [FL, sum_range_add, sum_range_succ', hf]
  have hQ0 : Q ((0 : ℕ) : ℤ) = 0 := by decide
  rw [hQ0]
  simp only [Int.cast_zero, mul_zero]
  have he0 : e 0 = 1 := (e_eq_one_iff 0).mpr ⟨0, by simp⟩
  rw [he0]
  have : ∑ k ∈ range X, e (α * (Q ((k + 1 : ℕ) : ℤ) : ℝ)) + 1 +
      ∑ k ∈ range d, e (α * (Q ((X + 1 + k : ℕ) : ℤ) : ℝ)) -
      ∑ k ∈ range X, e (α * (Q ((k + 1 : ℕ) : ℤ) : ℝ)) =
      1 + ∑ k ∈ range d, e (α * (Q ((X + 1 + k : ℕ) : ℤ) : ℝ)) := by ring
  rw [this]
  calc ‖1 + ∑ k ∈ range d, e (α * (Q ((X + 1 + k : ℕ) : ℤ) : ℝ))‖
      ≤ ‖(1 : ℂ)‖ + ∑ k ∈ range d, ‖e (α * (Q ((X + 1 + k : ℕ) : ℤ) : ℝ))‖ :=
        le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
    _ = 1 + d := by simp [norm_e]
    _ = ((X + 1 + d : ℕ) : ℝ) - X := by push_cast; ring

/-- **The Weyl sum near a rational point.** For `q ≥ 1`, `a ∈ ℤ` and any `β`,
`|f(a/q + β) − S(q, a)·f(β)| ≤ π·|β|·6q·L³ + 12q`, where `L = 6q·(⌊X/6q⌋ + 1) ≤ X + 6q`.
(Here `f(β) = ∑_{x≤X} e(β·Q(x))` plays the role of the singular-integral factor `v(β)`.) -/
theorem near_rational (X q : ℕ) (hq : 0 < q) (a : ℤ) (β : ℝ) :
    ‖fQ ((a : ℝ) / q + β) X - Scomp q a * fQ β X‖ ≤
      Real.pi * |β| * (6 * q) * ((6 * q * (X / (6 * q) + 1) : ℕ) : ℝ) ^ 3 + 12 * q := by
  set T := X / (6 * q) + 1
  set L := 6 * q * T
  have hL : X + 1 ≤ L := by
    have := Nat.lt_mul_div_succ X (show 0 < 6 * q by omega)
    simp only [L, T]; omega
  have hLX : L ≤ X + 6 * q := by
    have := Nat.mul_div_le X (6 * q)
    simp only [L, T]; rw [Nat.mul_add, mul_one]; omega
  have hLX' : (L : ℝ) - X ≤ 6 * q := by
    have : (L : ℝ) ≤ X + 6 * q := by exact_mod_cast hLX
    linarith
  have h1 := FL_sub_fQ ((a : ℝ) / q + β) X L hL
  have h2 := FL_sub_fQ β X L hL
  have h3 := block_approx q T hq a β
  have hS := norm_Scomp_le q hq a
  have hsplit : fQ ((a : ℝ) / q + β) X - Scomp q a * fQ β X =
      -(FL ((a : ℝ) / q + β) L - fQ ((a : ℝ) / q + β) X) +
      (FL ((a : ℝ) / q + β) L - Scomp q a * FL β L) +
      Scomp q a * (FL β L - fQ β X) := by ring
  rw [hsplit]
  calc ‖-(FL ((a : ℝ) / q + β) L - fQ ((a : ℝ) / q + β) X) +
        (FL ((a : ℝ) / q + β) L - Scomp q a * FL β L) + Scomp q a * (FL β L - fQ β X)‖
      ≤ ‖FL ((a : ℝ) / q + β) L - fQ ((a : ℝ) / q + β) X‖ +
        ‖FL ((a : ℝ) / q + β) L - Scomp q a * FL β L‖ +
        ‖Scomp q a‖ * ‖FL β L - fQ β X‖ := by
        refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) ?_) ?_)
        · rw [norm_neg]
        · rw [norm_mul]
    _ ≤ (6 * q) + Real.pi * |β| * (6 * q) * ((L : ℕ) : ℝ) ^ 3 + 1 * (6 * q) := by
        gcongr
        · linarith
        · linarith
    _ = Real.pi * |β| * (6 * q) * ((L : ℕ) : ℝ) ^ 3 + 12 * q := by ring

end Weyl

#print axioms Weyl.near_rational

#print axioms Weyl.f_rational
