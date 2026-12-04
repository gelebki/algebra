import Proofs.VietaSeven

/-!
# Mordell's bound for cubic exponential sums modulo a prime

For a prime `p ≥ 5` and a cubic `f(x) = A x³ + b x² + c x` with `A ≠ 0 (mod p)`:

  `|∑_{x mod p} e(f(x)/p)|⁶ ≤ 36 p⁴`,   i.e. `|∑| ≤ 36^{1/6} p^{2/3}`.

Proof (Mordell): average `|T|⁶` over all `(A, b, c)`; by orthogonality this counts pairs of triples
with equal power sums, which are permutations of each other (Newton), giving `≤ 6p³·p³`; finally
`|T|` is constant on the orbit of `(A,b,c)` under `x ↦ λx + μ`, which has `≥ p(p−1)/3` elements.
-/

set_option linter.mathlibStandardSet false

namespace Mordell

open Finset

section Count

variable {F : Type*} [Field F] [DecidableEq F]

/-- In a field, the solutions `z` of `z² − s z + t = 0` form a set of size at most 2. -/
lemma quad_roots_card [Fintype F] (s t : F) :
    #{z : F | z ^ 2 - s * z + t = 0} ≤ 2 := by
  by_cases h : ∃ r : F, r ^ 2 - s * r + t = 0
  · obtain ⟨r, hr⟩ := h
    calc #{z : F | z ^ 2 - s * z + t = 0} ≤ #({r, s - r} : Finset F) := by
          apply card_le_card
          intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz
          have : (z - r) * (z + r - s) = 0 := by linear_combination hz - hr
          rcases mul_eq_zero.mp this with h1 | h1
          · simp [show z = r by linear_combination h1]
          · simp [show z = s - r by linear_combination h1]
      _ ≤ 2 := card_le_two
  · push Not at h
    have : ({z : F | z ^ 2 - s * z + t = 0} : Finset F) = ∅ := by
      apply eq_empty_of_forall_notMem; intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact h z hz
    rw [this]; simp

/-- Power sums of a triple. -/
def ps (k : ℕ) (x : Fin 3 → F) : F := x 0 ^ k + x 1 ^ k + x 2 ^ k

/-- If two triples have equal first three power sums (and `2, 3` are invertible), the first
coordinate of the second is a coordinate of the first, and the rest solve a quadratic. -/
lemma same_ps (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (x y : Fin 3 → F)
    (e1 : ps 1 y = ps 1 x) (e2 : ps 2 y = ps 2 x) (e3 : ps 3 y = ps 3 x) :
    (y 0 = x 0 ∨ y 0 = x 1 ∨ y 0 = x 2) ∧
      y 1 ^ 2 - (ps 1 x - y 0) * y 1 + (y 0 ^ 2 - ps 1 x * y 0 + (ps 1 x ^ 2 - ps 2 x) / 2) = 0 ∧
      y 2 = ps 1 x - y 0 - y 1 := by
  simp only [ps, pow_one] at e1 e2 e3 ⊢
  set a := x 0; set b := x 1; set c := x 2
  set u := y 0; set v := y 1; set w := y 2
  have hw : w = a + b + c - u - v := by linear_combination e1
  -- elementary symmetric functions agree
  have E2 : u * v + u * w + v * w = a * b + a * c + b * c := by
    have : 2 * (u * v + u * w + v * w) = 2 * (a * b + a * c + b * c) := by
      linear_combination (u + v + w + a + b + c) * e1 - e2
    exact mul_left_cancel₀ h2 this
  have E3 : u * v * w = a * b * c := by
    have : 6 * (u * v * w) = 6 * (a * b * c) := by
      linear_combination 2 * e3 - 2 * ((u + v + w) ^ 2 + (u + v + w) * (a + b + c) + (a + b + c) ^ 2) * e1
        + 6 * (u + v + w) * E2 + 6 * (a * b + a * c + b * c) * e1
    have h6 : (6 : F) ≠ 0 := by
      have : (6 : F) = 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero h2 h3
    exact mul_left_cancel₀ h6 this
  refine ⟨?_, ?_, hw⟩
  · have : (u - a) * (u - b) * (u - c) = 0 := by
      linear_combination u ^ 2 * e1 - u * E2 + E3
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right; left; linear_combination h
    · right; right; linear_combination h
  · have hv : v ^ 2 - (a + b + c - u) * v + (u ^ 2 - (a + b + c) * u + ((a+b+c)^2 - (a^2+b^2+c^2)) / 2)
        = 0 := by
      have hE : (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) = 2 * (a * b + a * c + b * c) := by ring
      rw [hE, mul_div_cancel_left₀ _ h2]
      linear_combination (u + v) * e1 - E2
    simpa using hv

/-- At most six triples share all three power sums with a given triple. -/
lemma card_same_ps [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (x : Fin 3 → F) :
    #{y : Fin 3 → F | ps 1 y = ps 1 x ∧ ps 2 y = ps 2 x ∧ ps 3 y = ps 3 x} ≤ 6 := by
  set S := ({y : Fin 3 → F | ps 1 y = ps 1 x ∧ ps 2 y = ps 2 x ∧ ps 3 y = ps 3 x} : Finset _)
  set quad := fun u z : F => z ^ 2 - (ps 1 x - u) * z + (u ^ 2 - ps 1 x * u + (ps 1 x ^ 2 - ps 2 x) / 2)
  set U : Finset (F × F) := ({x 0, x 1, x 2} : Finset F).biUnion
    (fun u => ({u} : Finset F) ×ˢ ({z : F | quad u z = 0} : Finset F))
  have hinj : Set.InjOn (fun y : Fin 3 → F => (y 0, y 1)) S := by
    intro y hy y' hy' he
    simp only [Prod.mk.injEq] at he
    simp only [S, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy hy'
    have h1 := (same_ps h2 h3 x y hy.1 hy.2.1 hy.2.2).2.2
    have h1' := (same_ps h2 h3 x y' hy'.1 hy'.2.1 hy'.2.2).2.2
    funext i; fin_cases i
    · exact he.1
    · exact he.2
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [h1, h1', he.1, he.2]
  have hmaps : Set.MapsTo (fun y : Fin 3 → F => (y 0, y 1)) S U := by
    intro y hy
    simp only [S, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy
    obtain ⟨h0, hq, -⟩ := same_ps h2 h3 x y hy.1 hy.2.1 hy.2.2
    simp only [U, coe_biUnion, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_iUnion, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and,
      exists_prop]
    exact ⟨y 0, by tauto, rfl, hq⟩
  calc #S ≤ #U := card_le_card_of_injOn _ hmaps hinj
    _ ≤ ∑ u ∈ ({x 0, x 1, x 2} : Finset F), #(({u} : Finset F) ×ˢ ({z : F | quad u z = 0} : Finset F)) :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ ({x 0, x 1, x 2} : Finset F), 2 := by
        apply sum_le_sum; intro u _
        rw [card_product, card_singleton, one_mul]
        exact quad_roots_card _ _
    _ ≤ 3 * 2 := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ card_le_three
    _ = 6 := by norm_num

/-- Pairs of triples with all three power sums equal: at most `6 p³`. -/
lemma card_pairs [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    #{xy : (Fin 3 → F) × (Fin 3 → F) | ps 1 xy.2 = ps 1 xy.1 ∧ ps 2 xy.2 = ps 2 xy.1 ∧
      ps 3 xy.2 = ps 3 xy.1} ≤ 6 * Fintype.card F ^ 3 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  calc ∑ x : Fin 3 → F, #{y : Fin 3 → F | ps 1 y = ps 1 x ∧ ps 2 y = ps 2 x ∧ ps 3 y = ps 3 x}
      ≤ ∑ _x : Fin 3 → F, 6 := sum_le_sum fun x _ => card_same_ps h2 h3 x
    _ = 6 * Fintype.card F ^ 3 := by
        rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin]; ring

/-- Cube roots: `z³ = w³` has at most three solutions `z`. -/
lemma card_cube_roots [Fintype F] (w : F) : #{z : F | z ^ 3 = w ^ 3} ≤ 3 := by
  calc #{z : F | z ^ 3 = w ^ 3} ≤ #(({w} : Finset F) ∪ ({z : F | z ^ 2 - (-w) * z + w ^ 2 = 0} : Finset F)) := by
        apply card_le_card; intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        have : (z - w) * (z ^ 2 - (-w) * z + w ^ 2) = 0 := by linear_combination hz
        rcases mul_eq_zero.mp this with h | h
        · simp [show z = w by linear_combination h]
        · simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and]; right; exact h
    _ ≤ #({w} : Finset F) + #({z : F | z ^ 2 - (-w) * z + w ^ 2 = 0} : Finset F) := card_union_le _ _
    _ ≤ 1 + 2 := by rw [card_singleton]; exact Nat.add_le_add_left (quad_roots_card _ _) 1

end Count

section Sums

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ψ(x) = e(x/p)`. -/
noncomputable abbrev ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar

lemma ψ_neg (z : ZMod p) : ψ p (-z) = (starRingEnd ℂ) (ψ p z) := by
  rw [AddChar.map_neg_eq_inv, ψ, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

lemma norm_ψ (z : ZMod p) : ‖ψ p z‖ = 1 := by
  simp only [ψ, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma orth (t : ZMod p) : ∑ x : ZMod p, ψ p (x * t) = if t = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ψ p) t (ZMod.isPrimitive_stdAddChar p)
  rw [this, ZMod.card]; split_ifs <;> simp

/-- The cubic exponential sum `T(A,b,c) = ∑_x e((A x³ + b x² + c x)/p)`. -/
noncomputable def T (A b c : ZMod p) : ℂ := ∑ x : ZMod p, ψ p (A * x ^ 3 + b * x ^ 2 + c * x)

lemma T_cube (A b c : ZMod p) :
    T p A b c ^ 3 = ∑ x : Fin 3 → ZMod p, ψ p (A * ps 3 x + b * ps 2 x + c * ps 1 x) := by
  rw [T, ← Fin.prod_const, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; simp only [ps]; ring

lemma conj_T_cube (A b c : ZMod p) :
    (starRingEnd ℂ) (T p A b c) ^ 3 =
      ∑ y : Fin 3 → ZMod p, ψ p (-(A * ps 3 y + b * ps 2 y + c * ps 1 y)) := by
  rw [← map_pow, T_cube, map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [ψ_neg]

/-- **Sixth moment.** `∑_{A,b,c} |T|⁶ = p³ · #{pairs of triples with equal power sums}`. -/
lemma sixth_moment :
    ((∑ A : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ‖T p A b c‖ ^ 6 : ℝ) : ℂ) =
      (p : ℂ) ^ 3 * (#{xy : (Fin 3 → ZMod p) × (Fin 3 → ZMod p) | ps 1 xy.2 = ps 1 xy.1 ∧
        ps 2 xy.2 = ps 2 xy.1 ∧ ps 3 xy.2 = ps 3 xy.1} : ℂ) := by
  have hpt : ∀ A b c : ZMod p, ((‖T p A b c‖ ^ 6 : ℝ) : ℂ) =
      T p A b c ^ 3 * (starRingEnd ℂ) (T p A b c) ^ 3 := by
    intro A b c
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have inner : ∀ x y : Fin 3 → ZMod p, ∑ A : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      ψ p (A * ps 3 x + b * ps 2 x + c * ps 1 x) * ψ p (-(A * ps 3 y + b * ps 2 y + c * ps 1 y)) =
      if ps 1 y = ps 1 x ∧ ps 2 y = ps 2 x ∧ ps 3 y = ps 3 x then (p : ℂ) ^ 3 else 0 := by
    intro x y
    have e : ∀ A b c : ZMod p, ψ p (A * ps 3 x + b * ps 2 x + c * ps 1 x) *
        ψ p (-(A * ps 3 y + b * ps 2 y + c * ps 1 y)) =
        ψ p (A * (ps 3 x - ps 3 y)) * ψ p (b * (ps 2 x - ps 2 y)) * ψ p (c * (ps 1 x - ps 1 y)) := by
      intro A b c
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp only [e, ← mul_sum, ← sum_mul, orth, sub_eq_zero]
    by_cases h1 : ps 1 x = ps 1 y <;> by_cases h2 : ps 2 x = ps 2 y <;> by_cases h3 : ps 3 x = ps 3 y <;>
      simp [h1, h2, h3, eq_comm] <;> ring
  simp only [Complex.ofReal_sum, hpt, T_cube, conj_T_cube, sum_mul_sum]
  have reorg : ∑ A : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ x : Fin 3 → ZMod p, ∑ y : Fin 3 → ZMod p,
      ψ p (A * ps 3 x + b * ps 2 x + c * ps 1 x) * ψ p (-(A * ps 3 y + b * ps 2 y + c * ps 1 y)) =
      ∑ u : (Fin 3 → ZMod p) × (Fin 3 → ZMod p), ∑ t : ZMod p × ZMod p × ZMod p,
      ψ p (t.1 * ps 3 u.1 + t.2.1 * ps 2 u.1 + t.2.2 * ps 1 u.1) *
        ψ p (-(t.1 * ps 3 u.2 + t.2.1 * ps 2 u.2 + t.2.2 * ps 1 u.2)) := by
    have h1 : ∑ A : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ∑ x : Fin 3 → ZMod p, ∑ y : Fin 3 → ZMod p,
        ψ p (A * ps 3 x + b * ps 2 x + c * ps 1 x) * ψ p (-(A * ps 3 y + b * ps 2 y + c * ps 1 y)) =
        ∑ t : ZMod p × ZMod p × ZMod p, ∑ u : (Fin 3 → ZMod p) × (Fin 3 → ZMod p),
        ψ p (t.1 * ps 3 u.1 + t.2.1 * ps 2 u.1 + t.2.2 * ps 1 u.1) *
          ψ p (-(t.1 * ps 3 u.2 + t.2.1 * ps 2 u.2 + t.2.2 * ps 1 u.2)) := by
      simp only [Fintype.sum_prod_type]
    rw [h1]; exact Finset.sum_comm
  rw [reorg]
  simp only [Fintype.sum_prod_type, inner]
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Affine substitution `x ↦ λx + μ` leaves `|T|` unchanged. -/
lemma T_affine (A b c l m : ZMod p) (hl : l ≠ 0) :
    T p A b c = ψ p (A * m ^ 3 + b * m ^ 2 + c * m) *
      T p (A * l ^ 3) ((3 * A * m + b) * l ^ 2) ((3 * A * m ^ 2 + 2 * b * m + c) * l) := by
  rw [T, T, mul_sum]
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x => l * x + m, invFun := fun y => l⁻¹ * (y - m),
      left_inv := fun x => by field_simp; ring, right_inv := fun y => by field_simp; ring }
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1; simp only [e, Equiv.coe_fn_mk]; ring

lemma norm_T_affine (A b c l m : ZMod p) (hl : l ≠ 0) :
    ‖T p (A * l ^ 3) ((3 * A * m + b) * l ^ 2) ((3 * A * m ^ 2 + 2 * b * m + c) * l)‖ = ‖T p A b c‖ := by
  rw [T_affine p A b c l m hl, norm_mul, norm_ψ, one_mul]

/-- **Mordell's bound.** For `p ≥ 5` prime and `A ≠ 0`: `|T(A,b,c)|⁶ ≤ 36 p⁴`. -/
theorem mordell (h5 : 5 ≤ p) (A b c : ZMod p) (hA : A ≠ 0) : ‖T p A b c‖ ^ 6 ≤ 36 * (p : ℝ) ^ 4 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  -- total sixth moment
  have htot : (∑ A : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ‖T p A b c‖ ^ 6 : ℝ) ≤ 6 * (p : ℝ) ^ 6 := by
    have h := sixth_moment p
    have hc := card_pairs (F := ZMod p) h2 h3
    rw [ZMod.card] at hc
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    have : ((p : ℂ) ^ 3 * (#{xy : (Fin 3 → ZMod p) × (Fin 3 → ZMod p) | ps 1 xy.2 = ps 1 xy.1 ∧
        ps 2 xy.2 = ps 2 xy.1 ∧ ps 3 xy.2 = ps 3 xy.1} : ℂ)).re = (p : ℝ) ^ 3 *
        #{xy : (Fin 3 → ZMod p) × (Fin 3 → ZMod p) | ps 1 xy.2 = ps 1 xy.1 ∧
        ps 2 xy.2 = ps 2 xy.1 ∧ ps 3 xy.2 = ps 3 xy.1} := by
      rw [show (p : ℂ) ^ 3 = ((p : ℝ) ^ 3 : ℝ) by push_cast; ring, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [this]
    have hc' : (#{xy : (Fin 3 → ZMod p) × (Fin 3 → ZMod p) | ps 1 xy.2 = ps 1 xy.1 ∧
        ps 2 xy.2 = ps 2 xy.1 ∧ ps 3 xy.2 = ps 3 xy.1} : ℝ) ≤ 6 * (p : ℝ) ^ 3 := by exact_mod_cast hc
    nlinarith [pow_pos hp0 3]
  -- the orbit of (A,b,c)
  set φ : ZMod p × ZMod p → ZMod p × ZMod p × ZMod p := fun lm =>
    (A * lm.1 ^ 3, (3 * A * lm.2 + b) * lm.1 ^ 2, (3 * A * lm.2 ^ 2 + 2 * b * lm.2 + c) * lm.1)
  set D : Finset (ZMod p × ZMod p) := ({l : ZMod p | l ≠ 0} : Finset _) ×ˢ univ
  have hD : #D = (p - 1) * p := by
    simp only [D, card_product, card_univ, ZMod.card]
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hfib : ∀ v ∈ D.image φ, #{lm ∈ D | φ lm = v} ≤ 3 := by
    intro v hv
    obtain ⟨⟨l0, m0⟩, hl0, rfl⟩ := mem_image.mp hv
    calc #{lm ∈ D | φ lm = φ (l0, m0)} ≤ #({z : ZMod p | z ^ 3 = l0 ^ 3} : Finset _) := by
          apply card_le_card_of_injOn (fun lm => lm.1)
          · intro lm hlm
            simp only [coe_filter, Set.mem_setOf_eq, φ, Prod.mk.injEq] at hlm
            simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and]
            exact mul_left_cancel₀ hA hlm.2.1
          · intro lm hlm lm' hlm' he
            simp only [coe_filter, Set.mem_setOf_eq, φ, Prod.mk.injEq] at hlm hlm'
            have hl : lm.1 ≠ 0 := by
              have := hlm.1; simp only [D, mem_product, mem_filter, mem_univ, true_and] at this
              exact this.1
            simp only at he
            have e2 := hlm.2.2.1.trans hlm'.2.2.1.symm
            rw [he] at e2
            have hl2 : lm'.1 ^ 2 ≠ 0 := pow_ne_zero 2 (he ▸ hl)
            have := mul_right_cancel₀ hl2 e2
            have h3A : 3 * A ≠ 0 := mul_ne_zero h3 hA
            have hm : lm.2 = lm'.2 := mul_left_cancel₀ h3A (by linear_combination this)
            exact Prod.ext he hm
      _ ≤ 3 := card_cube_roots l0
  have hcard : (p - 1) * p ≤ 3 * #(D.image φ) := by
    rw [← hD]; exact card_le_mul_card_image D 3 hfib
  -- every point of the orbit has the same |T|
  have hconst : ∀ v ∈ D.image φ, ‖T p v.1 v.2.1 v.2.2‖ = ‖T p A b c‖ := by
    intro v hv
    obtain ⟨⟨l, m⟩, hl, rfl⟩ := mem_image.mp hv
    simp only [D, mem_product, mem_filter, mem_univ, true_and] at hl
    exact norm_T_affine p A b c l m hl.1
  have horb : (#(D.image φ) : ℝ) * ‖T p A b c‖ ^ 6 ≤ 6 * (p : ℝ) ^ 6 := by
    calc (#(D.image φ) : ℝ) * ‖T p A b c‖ ^ 6 = ∑ v ∈ D.image φ, ‖T p v.1 v.2.1 v.2.2‖ ^ 6 := by
          rw [sum_congr rfl fun v hv => by rw [hconst v hv], sum_const, nsmul_eq_mul]
      _ ≤ ∑ v : ZMod p × ZMod p × ZMod p, ‖T p v.1 v.2.1 v.2.2‖ ^ 6 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = ∑ A : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ‖T p A b c‖ ^ 6 := by
          simp only [Fintype.sum_prod_type]
      _ ≤ 6 * (p : ℝ) ^ 6 := htot
  have hcardR : ((p : ℝ) - 1) * p ≤ 3 * (#(D.image φ) : ℝ) := by
    have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hp.out.two_le; omega)]; simp
    rw [← this]; exact_mod_cast hcard
  have hT0 : 0 ≤ ‖T p A b c‖ ^ 6 := by positivity
  have hpp : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    linarith
  -- combine
  have h1 : ((p : ℝ) - 1) * p * ‖T p A b c‖ ^ 6 ≤ 18 * (p : ℝ) ^ 6 := by nlinarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    linarith
  by_contra hcon
  push Not at hcon
  have : ((p : ℝ) - 1) * p * (36 * (p : ℝ) ^ 4) < ((p : ℝ) - 1) * p * ‖T p A b c‖ ^ 6 :=
    mul_lt_mul_of_pos_left hcon (by positivity)
  nlinarith [pow_pos hp0 4, pow_pos hp0 5]

end Sums

section Link

open Weyl

variable (p : ℕ) [hp : Fact p.Prime]

lemma e_eq_ψ (j : ℤ) : e ((j : ℝ) / p) = ψ p (j : ZMod p) := by
  rw [ψ, ZMod.stdAddChar_coe, e]
  congr 1; push_cast; ring

/-- For a prime `p ≥ 5` and `p ∤ a`, `S(p, a) = T(a/6, 0, −a/6)/p`. -/
lemma Scomp_eq_T (h5 : 5 ≤ p) (a : ℤ) :
    Scomp p a = (1 / (p : ℂ)) * T p ((a : ZMod p) * (6 : ZMod p)⁻¹) 0 (-((a : ZMod p) * (6 : ZMod p)⁻¹)) := by
  have hp0 : 0 < p := hp.out.pos
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 : p ∣ 2 * 3 := this
    rcases (Nat.Prime.dvd_mul hp.out).mp h2 with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  set g : ℕ → ℂ := fun r => e ((a : ℝ) / p * (Q r : ℝ))
  have hg : ∀ r : ℕ, g r = ψ p ((a : ZMod p) * (6 : ZMod p)⁻¹ * (r : ZMod p) ^ 3 + 0 * (r : ZMod p) ^ 2 +
      -((a : ZMod p) * (6 : ZMod p)⁻¹) * (r : ZMod p)) := by
    intro r
    simp only [g]
    have : (a : ℝ) / p * (Q r : ℝ) = ((a * Q r : ℤ) : ℝ) / p := by push_cast; ring
    rw [this, e_eq_ψ]
    congr 1
    have h6Q := six_Q (r : ℤ)
    have : ((Q r : ℤ) : ZMod p) = (6 : ZMod p)⁻¹ * ((r : ZMod p) ^ 3 - (r : ZMod p)) := by
      rw [eq_inv_mul_iff_mul_eq₀ h6]
      have := congrArg (fun z : ℤ => (z : ZMod p)) h6Q
      push_cast at this; exact this
    push_cast; rw [this]; ring
  have hper : ∀ r, g r = g (r % p) := by
    intro r; rw [hg, hg]; congr 3 <;> simp [ZMod.natCast_mod]
  unfold Scomp
  rw [show 6 * p = p * 6 by ring]
  change (1 / ((6 : ℂ) * p)) * ∑ r ∈ range (p * 6), g r = _
  rw [periodic_sum g p 6 hper]
  have hsum : ∑ r ∈ range p, g r = T p ((a : ZMod p) * (6 : ZMod p)⁻¹) 0 (-((a : ZMod p) * (6 : ZMod p)⁻¹)) := by
    rw [T]
    simp only [hg]
    refine sum_nbij (fun r => (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro r _; exact mem_univ _
    · intro r hr r' hr' h
      have := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (mem_range.mp hr), Nat.mod_eq_of_lt (mem_range.mp hr')] at this
    · intro x _
      exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro r _; rfl
  rw [hsum]
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  push_cast
  field_simp

/-- **Prime complete sums.** For a prime `p ≥ 5` with `p ∤ a`: `‖S(p, a)‖⁶ ≤ 36 / p²`. -/
theorem Scomp_prime (h5 : 5 ≤ p) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ‖Scomp p a‖ ^ 6 ≤ 36 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have : ((6 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.Prime.dvd_mul hp.out).mp (show p ∣ 2 * 3 from this) with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  have hA : (a : ZMod p) * (6 : ZMod p)⁻¹ ≠ 0 := by
    refine mul_ne_zero ?_ (inv_ne_zero h6)
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Scomp_eq_T p h5 a, norm_mul, mul_pow]
  have hm := mordell p h5 _ 0 (-((a : ZMod p) * (6 : ZMod p)⁻¹)) hA
  have : ‖(1 / (p : ℂ))‖ ^ 6 = 1 / (p : ℝ) ^ 6 := by
    rw [norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]
  rw [this]
  calc 1 / (p : ℝ) ^ 6 * ‖T p ((a : ZMod p) * (6 : ZMod p)⁻¹) 0 (-((a : ZMod p) * (6 : ZMod p)⁻¹))‖ ^ 6 ≤ 1 / (p : ℝ) ^ 6 * (36 * (p : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 36 / (p : ℝ) ^ 2 := by field_simp

end Link

end Mordell

#print axioms Mordell.mordell
#print axioms Mordell.Scomp_prime
