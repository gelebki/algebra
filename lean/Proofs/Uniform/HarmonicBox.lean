import Mathlib
import Proofs.SimplexCore

/-! The sign factors of the two asymmetric box detectors, with denominators
cleared. These lemmas convert a positive detector witness to seven terms.
They make no existence or equidistribution assertion. -/

namespace Tetrahedral

open Simplex

def auditTet (y : ℕ) : ℕ := (y + 1).choose 3

private lemma six_mul_auditTet (y : ℕ) : 6 * auditTet y = (y + 1) * y * (y - 1) := by
  unfold auditTet
  rw [Nat.choose_eq_descFactorial_div_factorial, show (3 : ℕ).factorial = 6 by rfl]
  have hdvd : 6 ∣ (y + 1).descFactorial 3 := by
    have := Nat.factorial_dvd_descFactorial (y + 1) 3
    rwa [show (3 : ℕ).factorial = 6 by rfl] at this
  rw [Nat.mul_div_cancel' hdvd, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero,
    show y + 1 - 2 = y - 1 by omega, show y + 1 - 1 = y by omega, show y + 1 - 0 = y + 1 by omega]
  ring

/-- `6 · auditTet y = y³ − y` (over the integers). -/
private lemma six_mul_auditTet_int (y : ℕ) : 6 * (auditTet y : ℤ) = (y : ℤ) ^ 3 - y := by
  have h := six_mul_auditTet y
  rcases y with _ | y
  · norm_num [auditTet, Nat.choose_eq_zero_of_lt]
  · have h2 : 6 * auditTet (y + 1) = (y + 2) * (y + 1) * y := by
      rw [h, Nat.add_sub_cancel]
    have h' : (6 * auditTet (y + 1) : ℤ) = ((y + 2) * (y + 1) * y : ℕ) := by exact_mod_cast h2
    rw [h']
    push_cast
    ring

/-- **Pairing identity**: `auditTet (x + t) + auditTet (x − t) = 2 · auditTet x + x · t²` for `t ≤ x`. -/
private theorem auditPairIdentity (x t : ℕ) (ht : t ≤ x) :
    auditTet (x + t) + auditTet (x - t) = 2 * auditTet x + x * t ^ 2 := by
  have h1 := six_mul_auditTet_int (x + t)
  have h2 := six_mul_auditTet_int (x - t)
  have h3 := six_mul_auditTet_int x
  have key : (6 : ℤ) * (auditTet (x + t) + auditTet (x - t)) = 6 * (2 * auditTet x + x * t ^ 2) := by
    push_cast [Nat.cast_sub ht] at h1 h2 h3 ⊢
    linear_combination h1 + h2 - 2 * h3
  have := mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) key
  exact_mod_cast this

/-- Nonzero tetrahedral numbers are entries of row 3. -/
private lemma isEntry_auditTet {y : ℕ} (hy : auditTet y ≠ 0) : IsEntry 3 (auditTet y) := by
  refine ⟨y + 1, ?_, rfl⟩
  by_contra h
  exact hy (Nat.choose_eq_zero_of_lt (by omega))

private lemma audit_sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha] <;> simpa using ih

/-- A list of tetrahedral numbers, with the zeros dropped, witnesses `SumOfAtMost 3`. -/
private lemma audit_sumOfAtMost_of_tets (ys : List ℕ) (n : ℕ) (hsum : (ys.map auditTet).sum = n) :
    SumOfAtMost 3 ys.length n := by
  refine ⟨(ys.map auditTet).filter (· ≠ 0), ?_, ?_, by rw [audit_sum_filter_ne_zero, hsum]⟩
  · exact (List.length_filter_le _ _).trans (by simp)
  · intro v hv
    rw [List.mem_filter] at hv
    obtain ⟨hv, hne⟩ := hv
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
    exact isEntry_auditTet (by simpa using hne)


/-- At cap 64, positivity of the axial detector's sign factor forces
the two short coordinates into the box. -/
theorem harmonic_114_sq_bounds (H : ℕ) (M x y z : ℤ)
    (hn : M = x ^ 2 + y ^ 2 + 4 * z ^ 2)
    (hc : M ≤ 64 * (H : ℤ) ^ 2)
    (hs : 64 * (x ^ 2 + y ^ 2) < M) :
    x ^ 2 ≤ (H : ℤ) ^ 2 ∧ y ^ 2 ≤ (H : ℤ) ^ 2 ∧ z ^ 2 ≤ ((4 * H : ℕ) : ℤ) ^ 2 := by
  push_cast
  constructor
  · nlinarith [sq_nonneg y]
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x, sq_nonneg y]

/-- At cap 76, the sign factor is
`1 - 76 X² - (76/52)² (Y²-Z²)²` on normalized sphere coordinates.
Here the long sphere coordinates before normalization are `2*y, 2*z`. -/
theorem harmonic_144_sq_bounds (H : ℕ) (M x y z : ℤ)
    (hM : 0 < M) (hn : M = x ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2)
    (hc : M ≤ 76 * (H : ℤ) ^ 2)
    (hs : 52 ^ 2 * (76 * x ^ 2 * M) + (76 * ((2 * y) ^ 2 - (2 * z) ^ 2)) ^ 2 <
      (52 * M) ^ 2) :
    x ^ 2 ≤ (H : ℤ) ^ 2 ∧ y ^ 2 ≤ ((4 * H : ℕ) : ℤ) ^ 2 ∧
      z ^ 2 ≤ ((4 * H : ℕ) : ℤ) ^ 2 := by
  let d : ℤ := 76 * ((2 * y) ^ 2 - (2 * z) ^ 2)
  change 52 ^ 2 * (76 * x ^ 2 * M) + d ^ 2 < (52 * M) ^ 2 at hs
  have hx : 76 * x ^ 2 < M := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) hM.le
    nlinarith [sq_nonneg d]
  have hd : d ^ 2 < (52 * M) ^ 2 := by
    have hp := mul_nonneg (sq_nonneg x) hM.le
    nlinarith
  have hpos : d < 52 * M := by
    by_contra! hb
    have hsum : 0 ≤ d + 52 * M := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) hsum]
  have hneg : -(52 * M) < d := by
    by_contra! hb
    have hsum : 0 ≤ -d + 52 * M := by omega
    have hsub : 0 ≤ -d - 52 * M := by omega
    nlinarith [mul_nonneg hsub hsum]
  dsimp [d] at hpos hneg
  push_cast
  constructor
  · nlinarith
  constructor
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]

/-- The upper-band cap 64 only needs the sign factor of an equatorial detector. -/
theorem harmonic_144_upper_sq_bounds (H : ℕ) (M x y z : ℤ)
    (hn : M = x ^ 2 + 4 * y ^ 2 + 4 * z ^ 2)
    (hc : M ≤ 64 * (H : ℤ) ^ 2) (hs : 64 * x ^ 2 < M) :
    x ^ 2 ≤ (H : ℤ) ^ 2 ∧ y ^ 2 ≤ ((4 * H : ℕ) : ℤ) ^ 2 ∧
      z ^ 2 ≤ ((4 * H : ℕ) : ℤ) ^ 2 := by
  push_cast
  constructor
  · nlinarith
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg z]
  · nlinarith [sq_nonneg x, sq_nonneg y]

private theorem box_natAbs (X : ℤ) (B : ℕ) (h : X ^ 2 ≤ (B : ℤ) ^ 2) :
    X.natAbs ≤ B := by
  have h' : (X.natAbs : ℤ) ^ 2 ≤ (B : ℤ) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]; exact h
  have h'' : X.natAbs ^ 2 ≤ B ^ 2 := by exact_mod_cast h'
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h''

theorem seven_of_bounded_centres (r k H c1 c2 c3 : ℕ) (x y z : ℤ)
    (hx : x.natAbs ≤ c1 * H) (hy : y.natAbs ≤ c2 * H) (hz : z.natAbs ≤ c3 * H)
    (hr : 3 * (r : ℤ) = ((c1 * H : ℤ) ^ 3 - c1 * H) +
      ((c2 * H : ℤ) ^ 3 - c2 * H) + ((c3 * H : ℤ) ^ 3 - c3 * H) +
      3 * H * (c1 * x ^ 2 + c2 * y ^ 2 + c3 * z ^ 2)) :
    SumOfAtMost 3 7 (auditTet k + r) := by
  have p1 := auditPairIdentity (c1 * H) x.natAbs hx
  have p2 := auditPairIdentity (c2 * H) y.natAbs hy
  have p3 := auditPairIdentity (c3 * H) z.natAbs hz
  have t1 := six_mul_auditTet_int (c1 * H)
  have t2 := six_mul_auditTet_int (c2 * H)
  have t3 := six_mul_auditTet_int (c3 * H)
  have liftEq (a b : ℕ) (e : a = b) : (a : ℤ) = (b : ℤ) := by exact_mod_cast e
  have a1 := liftEq _ _ p1
  have a2 := liftEq _ _ p2
  have a3 := liftEq _ _ p3
  push_cast at a1 a2 a3 t1 t2 t3
  simp only [sq_abs] at a1 a2 a3
  have eq : (auditTet (c1 * H + x.natAbs) + auditTet (c1 * H - x.natAbs) +
      auditTet (c2 * H + y.natAbs) + auditTet (c2 * H - y.natAbs) +
      auditTet (c3 * H + z.natAbs) + auditTet (c3 * H - z.natAbs) : ℕ) = r := by
    have e : ((auditTet (c1 * H + x.natAbs) : ℤ) + auditTet (c1 * H - x.natAbs) +
        auditTet (c2 * H + y.natAbs) + auditTet (c2 * H - y.natAbs) +
        auditTet (c3 * H + z.natAbs) + auditTet (c3 * H - z.natAbs)) = r := by
      have e3 : 3 * ((auditTet (c1 * H + x.natAbs) : ℤ) + auditTet (c1 * H - x.natAbs) +
          auditTet (c2 * H + y.natAbs) + auditTet (c2 * H - y.natAbs) +
          auditTet (c3 * H + z.natAbs) + auditTet (c3 * H - z.natAbs)) = 3 * (r : ℤ) := by
        linear_combination 3 * a1 + 3 * a2 + 3 * a3 + t1 + t2 + t3 - hr
      omega
    exact_mod_cast e
  apply audit_sumOfAtMost_of_tets
    [k, c1 * H + x.natAbs, c1 * H - x.natAbs, c2 * H + y.natAbs,
     c2 * H - y.natAbs, c3 * H + z.natAbs, c3 * H - z.natAbs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- A positive (1,1,4) detector witness gives seven tetrahedral terms. -/
theorem seven_of_harmonic_114 (r k H : ℕ) (M x y z : ℤ)
    (hn : M = x ^ 2 + y ^ 2 + 4 * z ^ 2)
    (hc : M ≤ 64 * (H : ℤ) ^ 2)
    (hs : 64 * (x ^ 2 + y ^ 2) < M)
    (hr : 3 * (r : ℤ) = 66 * (H : ℤ) ^ 3 - 6 * H + 3 * H * M) :
    SumOfAtMost 3 7 (auditTet k + r) := by
  obtain ⟨hx, hy, hz⟩ := harmonic_114_sq_bounds H M x y z hn hc hs
  refine seven_of_bounded_centres r k H 1 1 4 x y z ?_ ?_ ?_ ?_
  · simpa using box_natAbs x H hx
  · simpa using box_natAbs y H hy
  · exact box_natAbs z (4 * H) hz
  · push_cast
    linear_combination hr + 3 * (H : ℤ) * hn

/-- A positive (1,4,4) detector witness at cap 76 gives seven terms. -/
theorem seven_of_harmonic_144 (r k H : ℕ) (M x y z : ℤ)
    (hM : 0 < M) (hn : M = x ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2)
    (hc : M ≤ 76 * (H : ℤ) ^ 2)
    (hs : 52 ^ 2 * (76 * x ^ 2 * M) + (76 * ((2 * y) ^ 2 - (2 * z) ^ 2)) ^ 2 <
      (52 * M) ^ 2)
    (hr : 3 * (r : ℤ) = 129 * (H : ℤ) ^ 3 - 9 * H + 3 * H * M) :
    SumOfAtMost 3 7 (auditTet k + r) := by
  obtain ⟨hx, hy, hz⟩ := harmonic_144_sq_bounds H M x y z hM hn hc hs
  refine seven_of_bounded_centres r k H 1 4 4 x y z ?_ ?_ ?_ ?_
  · simpa using box_natAbs x H hx
  · exact box_natAbs y (4 * H) hy
  · exact box_natAbs z (4 * H) hz
  · push_cast
    linear_combination hr + 3 * (H : ℤ) * hn

/-- Regression above the paper-level finite endpoint. -/
theorem harmonic_114_large_regression :
    SumOfAtMost 3 7 7201695692423458041703546295283289843703103471873919493 := by
  have hw := seven_of_harmonic_114
    851020611741212798376484704638725665072927086345191424
    3365041164420540618 288230376151711744
    1124882373250991549464710257871132306
    124543655497724555 39093587862887141 526270591643277740
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : auditTet 3365041164420540618 = 6350675080682245243327061590644564178630176385528728069 := by
    have h := six_mul_auditTet_int 3365041164420540618
    have eq : ((3365041164420540618 : ℕ) : ℤ) ^ 3 - (3365041164420540618 : ℕ) =
        6 * 6350675080682245243327061590644564178630176385528728069 := by norm_num
    have q : (auditTet 3365041164420540618 : ℤ) =
        6350675080682245243327061590644564178630176385528728069 := by
      push_cast at h eq
      linarith
    exact_mod_cast q
  rw [hk] at hw
  norm_num at hw ⊢
  exact hw

#print axioms seven_of_harmonic_114
#print axioms seven_of_harmonic_144
#print axioms harmonic_114_large_regression

end Tetrahedral
