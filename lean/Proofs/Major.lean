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

end Weyl

#print axioms Weyl.f_rational
