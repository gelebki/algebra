import Proofs.ManyFour

/-!
# Distinct sums of three tetrahedral numbers: `A₃(N) ≫ N^{5/6 − ε}`

`Q(x) = (x³ − x)/6` on `I X = [1, X]`.

* `J₃` counts solutions of `Q a + Q b + Q c = Q d + Q e + Q g` in `[1, X]⁶`.
* **`J3_sq_le`:** `J₃² ≤ J₄·J₂`. Write `J₃ = Σ_t A(t)·B(t)`, where `A(t) = #{z ∈ [1,X]⁴ : W z = t}` with
  `W z = Q z₁ + Q z₂ − Q z₃ − Q z₄`, and `B(t) = #{(b, d) : Q d − Q b = t}`. Then apply Cauchy–Schwarz,
  using `Σ A² = J₄` and `Σ B² ≤ J₂`.
* **`three_sums`:** `X¹² ≤ |S₃|²·J₄·J₂`, where `S₃` is the set of distinct sums `Q a + Q b + Q c`. This is
  Cauchy–Schwarz on `r₃`, with `Σ r₃ = X³` and `Σ r₃² = J₃`.
* **`three_sums_hua`:** with `J₂ ≤ X²(1 + 2D)` and `J₄ ≤ 66X⁵T²` (`D`, `T` divisor bounds), one gets
  `X⁵ ≤ 66(1 + 2D)T²·|S₃|²`. So `|S₃| ≫ X^{5/2−ε}`; since `S₃ ⊆ [0, 3X³]`, this is `A₃(N) ≫ N^{5/6−ε}`.

This is the classical Hua-type count (`δ = 1/2`), not a new result. It improves on `TwoShift.lean`'s `7/9`.
-/

namespace Weyl

open Finset

/-! ### Two generic fibre identities -/

lemma fiber_mul {α : Type*} (S : Finset α) (f : α → ℤ) (g : ℤ → ℕ) (U : Finset ℤ)
    (hU : ∀ x ∈ S, f x ∈ U) :
    ∑ x ∈ S, g (f x) = ∑ t ∈ U, (S.filter (fun x => f x = t)).card * g t := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := U) hU]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, smul_eq_mul]

lemma fiber_sq {α : Type*} (S : Finset α) (f : α → ℤ) (U : Finset ℤ) (hU : ∀ x ∈ S, f x ∈ U) :
    ∑ t ∈ U, (S.filter (fun x => f x = t)).card ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, if f x = f y then 1 else 0 := by
  have h1 : ∀ x ∈ S, (∑ y ∈ S, if f x = f y then 1 else 0) = (S.filter (fun y => f y = f x)).card := by
    intro x _; rw [card_filter]; refine sum_congr rfl fun y _ => ?_; simp [eq_comm]
  rw [sum_congr rfl h1, fiber_mul S f (fun t => (S.filter (fun y => f y = t)).card) U hU]
  refine sum_congr rfl fun t _ => ?_; ring

/-! ### The counts -/

abbrev T3 (X : ℕ) : Finset ((ℤ × ℤ) × ℤ) := (I X ×ˢ I X) ×ˢ I X
def sum3 (p : (ℤ × ℤ) × ℤ) : ℤ := Q p.1.1 + Q p.1.2 + Q p.2
abbrev P2 (X : ℕ) : Finset (ℤ × ℤ) := I X ×ˢ I X
def D2 (p : ℤ × ℤ) : ℤ := Q p.2 - Q p.1

/-- `J₃(X)`: pairs of triples with equal sums. -/
def J3 (X : ℕ) : ℕ := ∑ p ∈ T3 X, ∑ p' ∈ T3 X, if sum3 p = sum3 p' then 1 else 0

def S3 (X : ℕ) : Finset ℤ := (T3 X).image sum3

lemma R_eq (X : ℕ) (t : ℤ) : R X t = ((P2 X).filter (fun p => D2 p = t)).card := by
  unfold R D2; rw [card_filter, sum_product]

lemma J2_pairs (X : ℕ) : J2 X = ∑ p ∈ P2 X, ∑ p' ∈ P2 X, if D2 p = D2 p' then 1 else 0 := by
  unfold J2 D2; simp only [sum_product]
  symm
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  congr 1; apply propext; constructor <;> intro h <;> linarith

lemma J3_eq (X : ℕ) : J3 X = ∑ z ∈ V X, R X (W z) := by
  unfold J3 R T3 V W sum3
  simp only [sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun c _ => sum_congr rfl fun g _ => ?_
  congr 1; apply propext; constructor <;> intro h <;> linarith

/-- **`J₃² ≤ J₄ · J₂`.** -/
theorem J3_sq_le (X : ℕ) : ((J3 X : ℝ)) ^ 2 ≤ (J4 X : ℝ) * (J2 X : ℝ) := by
  classical
  set T := (V X).image W
  set T' := (P2 X).image D2
  set A : ℤ → ℕ := fun t => ((V X).filter (fun z => W z = t)).card
  set B : ℤ → ℕ := fun t => ((P2 X).filter (fun p => D2 p = t)).card
  have hJ3 : J3 X = ∑ t ∈ T, A t * B t := by
    rw [J3_eq, fiber_mul (V X) W (R X) T (fun z hz => mem_image_of_mem W hz)]
    refine sum_congr rfl fun t _ => ?_; rw [R_eq]
  have hJ4 : ∑ t ∈ T, A t ^ 2 = J4 X := by
    rw [fiber_sq (V X) W T (fun z hz => mem_image_of_mem W hz)]; rfl
  have hJ2 : ∑ t ∈ T ∪ T', B t ^ 2 = J2 X := by
    rw [fiber_sq (P2 X) D2 (T ∪ T') (fun p hp => mem_union_right _ (mem_image_of_mem D2 hp)), J2_pairs]
  have hB : ∑ t ∈ T, B t ^ 2 ≤ J2 X := by
    rw [← hJ2]; exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have key := sum_mul_sq_le_sq_mul_sq T (fun t => (A t : ℝ)) (fun t => (B t : ℝ))
  have e3 : (J3 X : ℝ) = ∑ t ∈ T, (A t : ℝ) * (B t : ℝ) := by rw [hJ3]; push_cast; rfl
  have e4 : ∑ t ∈ T, (A t : ℝ) ^ 2 = (J4 X : ℝ) := by rw [← hJ4]; push_cast; rfl
  have e2 : ∑ t ∈ T, (B t : ℝ) ^ 2 ≤ (J2 X : ℝ) := by exact_mod_cast hB
  rw [e3]
  calc (∑ t ∈ T, (A t : ℝ) * (B t : ℝ)) ^ 2 ≤ (∑ t ∈ T, (A t : ℝ) ^ 2) * ∑ t ∈ T, (B t : ℝ) ^ 2 := key
    _ ≤ (J4 X : ℝ) * (J2 X : ℝ) := by rw [e4]; exact mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _)

/-- `r₃(n)`. -/
def r3 (X : ℕ) (n : ℤ) : ℕ := ((T3 X).filter (fun p => sum3 p = n)).card

lemma sum_r3 (X : ℕ) : ∑ n ∈ S3 X, (r3 X n : ℝ) = (X : ℝ) ^ 3 := by
  have := card_eq_sum_card_image sum3 (T3 X)
  have hc : (T3 X).card = X ^ 3 := by simp [T3, I, card_product, Int.card_Icc]; ring
  rw [hc] at this
  unfold r3 S3
  exact_mod_cast this.symm

lemma sum_r3_sq (X : ℕ) : ∑ n ∈ S3 X, (r3 X n : ℝ) ^ 2 = (J3 X : ℝ) := by
  have h := fiber_sq (T3 X) sum3 (S3 X) (fun p hp => mem_image_of_mem sum3 hp)
  unfold J3 r3; rw [← h]; push_cast; rfl

/-- **Distinct three-term sums.** `X¹² ≤ |S₃|² · J₄ · J₂`. -/
theorem three_sums (X : ℕ) : ((X : ℝ) ^ 3) ^ 4 ≤ ((S3 X).card : ℝ) ^ 2 * ((J4 X : ℝ) * (J2 X : ℝ)) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := S3 X) (f := fun n => (r3 X n : ℝ))
  rw [sum_r3, sum_r3_sq] at hcs
  have h3 := J3_sq_le X
  calc ((X : ℝ) ^ 3) ^ 4 = (((X : ℝ) ^ 3) ^ 2) ^ 2 := by ring
    _ ≤ (((S3 X).card : ℝ) * J3 X) ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
    _ = ((S3 X).card : ℝ) ^ 2 * (J3 X : ℝ) ^ 2 := by ring
    _ ≤ ((S3 X).card : ℝ) ^ 2 * ((J4 X : ℝ) * (J2 X : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **With Hua's lemma.** If every `n ≤ 4X³` has at most `T ≥ 1` divisors and every `n ≤ X³` at most `D`,
then `X⁵ ≤ 66·(1 + 2D)·T²·|S₃|²`. -/
theorem three_sums_hua (X T D : ℕ) (hX : 1 ≤ X) (hT : 1 ≤ T)
    (hτ : ∀ n, 1 ≤ n → n ≤ 4 * X ^ 3 → n.divisors.card ≤ T)
    (hD : ∀ n, 1 ≤ n → n ≤ X ^ 3 → n.divisors.card ≤ D) :
    (X : ℝ) ^ 5 ≤ 66 * (1 + 2 * D) * (T : ℝ) ^ 2 * ((S3 X).card : ℝ) ^ 2 := by
  have h1 := three_sums X
  have h4 := J4_le_T X T hX hT hτ
  have h2 : (J2 X : ℝ) ≤ (X : ℝ) ^ 2 * (1 + 2 * D) := by
    have := J2_le X D hD
    have : (J2 X : ℝ) ≤ X * X + X * X * (2 * D) := by exact_mod_cast this
    nlinarith
  have hS : (0 : ℝ) ≤ ((S3 X).card : ℝ) ^ 2 := by positivity
  have hJ2 : (0 : ℝ) ≤ J2 X := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have big : ((X : ℝ) ^ 3) ^ 4 ≤ ((S3 X).card : ℝ) ^ 2 *
      ((66 * (X : ℝ) ^ 5 * (T : ℝ) ^ 2) * ((X : ℝ) ^ 2 * (1 + 2 * D))) := by
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hS)
    exact mul_le_mul h4 h2 hJ2 (by positivity)
  have e : ((X : ℝ) ^ 3) ^ 4 = (X : ℝ) ^ 7 * (X : ℝ) ^ 5 := by ring
  have e2 : ((S3 X).card : ℝ) ^ 2 * ((66 * (X : ℝ) ^ 5 * (T : ℝ) ^ 2) * ((X : ℝ) ^ 2 * (1 + 2 * D))) =
      (X : ℝ) ^ 7 * (66 * (1 + 2 * D) * (T : ℝ) ^ 2 * ((S3 X).card : ℝ) ^ 2) := by ring
  rw [e, e2] at big
  exact le_of_mul_le_mul_left big (by positivity)

end Weyl
