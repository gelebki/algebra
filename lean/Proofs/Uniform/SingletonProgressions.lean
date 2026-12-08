import Mathlib

/-! Exact ternary progression certificate for the seven-term singleton selector. -/
namespace Tetrahedral.SingletonProgressions

def numerator (E p r R j : ℤ) : ℤ :=
  3 * E * R - j * (3 * r^2 - 1) - 6 * p * j^2 * r - 4 * p^2 * j^3

/-- On one branch, a change in the lift changes the numerator by the same
    amount times a unit congruent to one modulo three. -/
theorem branch_difference (E p r R x y : ℤ) (h : x ≡ y [ZMOD 3]) :
    ∃ c : ℤ, numerator E p r R y - numerator E p r R x = (y-x)*(1+3*c) := by
  obtain ⟨t, ht⟩ := h.dvd
  have hy : y = x + 3*t := by linarith
  subst y
  refine ⟨-r^2 - 2*p*r*(2*x+3*t) - 4*p^2*(x^2+3*x*t+3*t^2), ?_⟩
  unfold numerator
  ring

theorem numerator_zero_mod_three (E p r R j : ℤ) (hp : ¬ (3 : ℤ) ∣ p) :
    numerator E p r R j ≡ 0 [ZMOD 3] := by
  have hh : numerator E p r R j ≡ j - 4*p^2*j^3 [ZMOD 3] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-E*R+j*r^2+2*p*j^2*r, ?_⟩
    unfold numerator
    ring
  apply hh.trans
  have hpm := Int.mod_modEq p 3
  have hjm := Int.mod_modEq j 3
  have hz : p % 3 ≠ 0 := by
    intro he
    exact hp (Int.dvd_iff_emod_eq_zero.mpr he)
  have he : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hc := hjm.symm.sub (((Int.ModEq.refl (n := 3) 4).mul (hpm.symm.pow 2)).mul (hjm.symm.pow 3))
  apply hc.trans
  rcases he with he | he <;> rcases hj with hj | hj | hj <;> rw [he, hj] <;> decide

/-- Given a compatible residue mod 3^m, the next root is obtained by one
    explicit digit; no trial scan of lift offsets is needed. -/
theorem next_digit (E p r R T j : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hj : numerator E p r R j ≡ T [ZMOD (3:ℤ)^m]) :
    numerator E p r R (j + (3:ℤ)^m * (((T - numerator E p r R j) / (3:ℤ)^m) % 3))
      ≡ T [ZMOD (3:ℤ)^(m+1)] := by
  let M := (3:ℤ)^m
  let u := (T - numerator E p r R j) / M
  let z := j + M*(u%3)
  change numerator E p r R z ≡ T [ZMOD (3:ℤ)^(m+1)]
  have hM : (3:ℤ) ∣ M := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    unfold M
    rw [hk, pow_add, pow_one]
    exact dvd_mul_right _ _
  have jz : j ≡ z [ZMOD 3] := Int.modEq_iff_dvd.mpr (by
    change (3:ℤ) ∣ (j + M*(u%3))-j
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hM _)
  obtain ⟨c, hc⟩ := branch_difference E p r R j z jz
  have hu : u*M = T - numerator E p r R j := Int.ediv_mul_cancel hj.dvd
  have hv : (3:ℤ) ∣ u - u%3 := (Int.mod_modEq u 3).dvd
  obtain ⟨v, hv⟩ := hv
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v-(u%3)*c, ?_⟩
  rw [pow_succ]
  change T - numerator E p r R z = (M*3)*(v-(u%3)*c)
  change numerator E p r R z - numerator E p r R j = ((j + M*(u%3))-j)*(1+3*c) at hc
  linear_combination -hc - hu + M*hv

/-- The executable recurrence: choose the corrected base-three digit. -/
def root (E p r R T t : ℤ) : ℕ → ℤ
  | 0 => t
  | a+1 =>
      let j := root E p r R T t a
      let M := (3:ℤ)^(a+1)
      j + M * (((T - numerator E p r R j) / M) % 3)

/-- The computed root is in the indicated branch and satisfies the target congruence. -/
theorem root_spec (E p r R T t : ℤ) (ht : numerator E p r R t ≡ T [ZMOD 3]) (a : ℕ) :
    root E p r R T t a ≡ t [ZMOD 3] ∧
      numerator E p r R (root E p r R T t a) ≡ T [ZMOD (3:ℤ)^(a+1)] := by
  induction a with
  | zero => exact ⟨Int.ModEq.refl _, by simpa [root] using ht⟩
  | succ a ih =>
    obtain ⟨hj, hjt⟩ := ih
    let j := root E p r R T t a
    let M := (3:ℤ)^(a+1)
    let w := ((T - numerator E p r R j) / M)%3
    change (j + M*w) ≡ t [ZMOD 3] ∧ numerator E p r R (j+M*w) ≡ T [ZMOD (3:ℤ)^(a+1+1)]
    refine ⟨?_, next_digit E p r R T j (a+1) (by omega) hjt⟩
    refine Int.ModEq.trans ?_ hj
    apply Int.modEq_iff_dvd.mpr
    have hM : (3:ℤ) ∣ M := by unfold M; rw [pow_succ]; exact dvd_mul_left _ _
    convert (dvd_mul_of_dvd_left hM (-w)) using 1
    ring

/-- With t=0,1,2, the recurrence already yields the canonical representative. -/
theorem root_bounds (E p r R T t : ℤ) (ht0 : 0 ≤ t) (ht3 : t < 3) (a : ℕ) :
    0 ≤ root E p r R T t a ∧ root E p r R T t a < (3:ℤ)^(a+1) := by
  induction a with
  | zero => exact ⟨ht0, by simpa [root] using ht3⟩
  | succ a ih =>
    let j := root E p r R T t a
    let M := (3:ℤ)^(a+1)
    let w := ((T - numerator E p r R j) / M)%3
    have hw0 : 0 ≤ w := Int.emod_nonneg _ (by norm_num)
    have hw3 : w < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hp : 0 < M := by dsimp [M]; positivity
    change 0 ≤ j + M*w ∧ j + M*w < (3:ℤ)^(a+1+1)
    rw [pow_succ]
    change 0 ≤ j + M*w ∧ j + M*w < M*3
    refine ⟨add_nonneg ih.1 (mul_nonneg hp.le hw0), ?_⟩
    have hw2 : w ≤ 2 := by omega
    have hh := mul_le_mul_of_nonneg_left hw2 hp.le
    linarith [ih.2]

theorem branch_equiv (E p r R T x y : ℤ) (m : ℕ) (hxy : x ≡ y [ZMOD 3])
    (hx : numerator E p r R x ≡ T [ZMOD (3:ℤ)^m]) :
    (numerator E p r R y ≡ T [ZMOD (3:ℤ)^m]) ↔ y ≡ x [ZMOD (3:ℤ)^m] := by
  obtain ⟨c,hc⟩ := branch_difference E p r R x y hxy
  have hcop : IsCoprime (3:ℤ) (1+3*c) := ⟨-c, 1, by ring⟩
  have eqv : ((3:ℤ)^m ∣ (y-x)*(1+3*c)) ↔ ((3:ℤ)^m ∣ y-x) :=
    ⟨hcop.pow_left.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  have he : (numerator E p r R y ≡ T [ZMOD (3:ℤ)^m]) ↔
      (numerator E p r R x ≡ numerator E p r R y [ZMOD (3:ℤ)^m]) :=
    ⟨fun hy => hx.trans hy.symm, fun h => h.symm.trans hx⟩
  rw [he, Int.modEq_iff_dvd, hc, eqv]
  exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm, fun h => h.symm.dvd⟩

/-- The centre cost can be reduced to the sum of coefficients modulo 3
    when checking divisibility by 3d at every nonzero ternary scale. -/
theorem cost_reduction (A B p : ℤ) (a : ℕ) (ha : 1 ≤ a) :
    (3:ℤ)^a * (A * ((3:ℤ)^a)^2 * p^2 - B) ≡ -(3:ℤ)^a*(B%3)
      [ZMOD (3:ℤ)^(a+1)] := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨q,hq⟩ := (Int.mod_modEq B 3).dvd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨q - A * ((3:ℤ)^b) * ((3:ℤ)^a) * p^2, ?_⟩
  rw [pow_succ]
  have hpow : (3:ℤ)^a = 3*(3:ℤ)^b := by rw [hb, pow_add, pow_one]
  calc
    -(3:ℤ)^a*(B%3) - (3:ℤ)^a*(A*((3:ℤ)^a)^2*p^2-B) =
        (3:ℤ)^a*(3*q-A*((3:ℤ)^a)^2*p^2) := by linear_combination (3:ℤ)^a*hq
    _ = (3:ℤ)^a*(3*q-A*(3*(3:ℤ)^b)*(3:ℤ)^a*p^2) := by rw [← hpow]; ring
    _ = (3:ℤ)^a*3*(q-A*(3:ℤ)^b*(3:ℤ)^a*p^2) := by ring

/-- One complete progression for each t = 0,1,2. A lift belongs to its
    branch's progression iff the residual quotient is integral. -/
theorem integral_progression (E p r R A B t : ℤ) (hp : ¬ (3:ℤ) ∣ p)
    (a : ℕ) (ha : 1 ≤ a) :
    let x := root E p r R (-(3:ℤ)^a*(B%3)) t a
    x ≡ t [ZMOD 3] ∧ ∀ y : ℤ, y ≡ t [ZMOD 3] →
      (((3:ℤ)^(a+1) ∣ numerator E p r R y -
          (3:ℤ)^a*(A*((3:ℤ)^a)^2*p^2 - B)) ↔
        y ≡ x [ZMOD (3:ℤ)^(a+1)]) := by
  let T := -(3:ℤ)^a*(B%3)
  have Tzero : T ≡ 0 [ZMOD 3] := by
    apply Int.modEq_zero_iff_dvd.mpr
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha
    unfold T
    rw [hk,pow_add,pow_one]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_right _ _)) _
  let x := root E p r R T t a
  obtain ⟨xt,hx⟩ := root_spec E p r R T t ((numerator_zero_mod_three E p r R t hp).trans Tzero.symm) a
  refine ⟨xt,fun y yt => ?_⟩
  have hc := cost_reduction A B p a ha
  change _ ≡ T [ZMOD (3:ℤ)^(a+1)] at hc
  have hv := branch_equiv E p r R T x y (a+1) (xt.trans yt.symm) hx
  constructor
  · intro h
    exact hv.mp ((Int.modEq_iff_dvd.mpr h).symm.trans hc)
  · intro h
    exact (hc.trans (hv.mpr h).symm).dvd

/-- The union of the three computed arithmetic progressions is exactly
    the set of allowable lifts, including negative lift indices. -/
theorem three_progressions (E p r R A B y : ℤ) (hp : ¬ (3:ℤ) ∣ p)
    (a : ℕ) (ha : 1 ≤ a) :
    ((3:ℤ)^(a+1) ∣ numerator E p r R y -
      (3:ℤ)^a*(A*((3:ℤ)^a)^2*p^2 - B)) ↔
      ∃ t : Fin 3, y ≡ root E p r R (-(3:ℤ)^a*(B%3)) t.val a
        [ZMOD (3:ℤ)^(a+1)] := by
  constructor
  · intro h
    let t : Fin 3 := ⟨(y%3).toNat, by
      have hh := Int.emod_lt_of_pos y (by norm_num : (0:ℤ)<3)
      omega⟩
    have ht : (t.val : ℤ) = y%3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hj : y ≡ (t.val : ℤ) [ZMOD 3] := by rw [ht]; exact (Int.mod_modEq y 3).symm
    exact ⟨t, ((integral_progression E p r R A B t.val hp a ha).2 y hj).mp h⟩
  · rintro ⟨t, h⟩
    obtain ⟨ht,hh⟩ := integral_progression E p r R A B t.val hp a ha
    have hd : (3:ℤ) ∣ (3:ℤ)^(a+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    exact (hh y ((h.of_dvd hd).trans ht)).mpr h

/-- The first member of a progression at or above the geometric lower bound. -/
def firstLift (P x L : ℤ) := L + (x-L)%P

theorem firstLift_spec (P x L : ℤ) (hp : 0 < P) :
    L ≤ firstLift P x L ∧ firstLift P x L < L+P ∧ firstLift P x L ≡ x [ZMOD P] := by
  refine ⟨?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ hp.ne')
  · unfold firstLift
    linarith [Int.emod_lt_of_pos (x-L) hp]
  · unfold firstLift
    convert (Int.ModEq.refl (n := P) L).add (Int.mod_modEq (x-L) P) using 1
    ring

/-- Exact interval enumeration: start at firstLift and advance by P;
    no other integer in [L,U] can pass the chosen congruence. -/
theorem lifts_in_interval (P x L U j : ℤ) (hp : 0 < P) :
    (L ≤ j ∧ j ≤ U ∧ j ≡ x [ZMOD P]) ↔
      ∃ s : ℕ, j = firstLift P x L + P * s ∧ j ≤ U := by
  obtain ⟨hl,hu,hx⟩ := firstLift_spec P x L hp
  constructor
  · rintro ⟨hLj,hjU,hj⟩
    obtain ⟨z,hz⟩ := (hx.trans hj.symm).dvd
    have hz0 : 0 ≤ z := by
      by_contra! hzn
      have hh := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hp.le
      linarith
    refine ⟨z.toNat,?_,hjU⟩
    rw [Int.toNat_of_nonneg hz0]
    linarith
  · rintro ⟨s,rfl,hs⟩
    refine ⟨?_,hs,?_⟩
    · exact hl.trans (le_add_of_nonneg_right (by positivity))
    · have h : firstLift P x L ≡ firstLift P x L + P*(s:ℤ) [ZMOD P] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨s, by ring⟩
      exact h.symm.trans hx

/-- The arithmetic specification of the optimized iterator used by the
    sweep: on an input interval, iterate only the three root classes. -/
theorem integral_lifts_in_interval (E p r R A B j L U : ℤ)
    (hp : ¬ (3:ℤ) ∣ p) (a : ℕ) (ha : 1 ≤ a) :
    (L ≤ j ∧ j ≤ U ∧ (3:ℤ)^(a+1) ∣ numerator E p r R j -
      (3:ℤ)^a*(A*((3:ℤ)^a)^2*p^2-B)) ↔
    ∃ (b : Fin 3) (z : ℕ), j =
      firstLift ((3:ℤ)^(a+1)) (root E p r R (-(3:ℤ)^a*(B%3)) b.val a) L +
        (3:ℤ)^(a+1)*z ∧ j ≤ U := by
  let P := (3:ℤ)^(a+1)
  have hP : 0 < P := by dsimp [P]; positivity
  have he := three_progressions E p r R A B j hp a ha
  constructor
  · rintro ⟨hl,hu,ha'⟩
    obtain ⟨b,hb⟩ := he.mp ha'
    exact ⟨b, (lifts_in_interval P _ L U j hP).mp ⟨hl,hu,hb⟩⟩
  · rintro ⟨b,z,hz,hu⟩
    obtain ⟨hl,hu,hj⟩ := (lifts_in_interval P
      (root E p r R (-(3:ℤ)^a*(B%3)) b.val a) L U j hP).mpr ⟨z,hz,hu⟩
    exact ⟨hl,hu,he.mpr ⟨b,hj⟩⟩

#print axioms integral_lifts_in_interval
#print axioms lifts_in_interval
#print axioms three_progressions
#print axioms integral_progression

end Tetrahedral.SingletonProgressions
