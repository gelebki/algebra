import Proofs.Uniform.SixWitness
import Proofs.Uniform.SixScales
import Proofs.ThreeSquares.Legendre
import Mathlib.Tactic.ReduceModChar

/-!
# Fixed quadratic forms for the six-term band

Scale `D = 4q`, `h = 5D = 20q`, `v ∈ [0, 20]`, `u = Dv/4 = qv`, `s = r/D`,
`N_v = s − 5(h² − 1 + 2u²)`.

* **Direct (paired) version** `six_of_direct`: centres `h+u, h, h−u` with independent offsets
  `X, y, Z`:  `r = 6Q(h) + 2hu² + (h+u)X² + hy² + (h−u)Z²`.  In scale form
  `4N_v = (20+v)X² + 20y² + (20−v)Z²`, `X ≤ h+u`, `y ≤ h`, `Z ≤ h−u` (`six_of_fixedDirect`).
* **Restricted version** `six_of_fixedRestricted` (through `six_of_witness`): centres `h−b, h, h+b`,
  offsets `u−d, y, u+d`: `N_v = 10b² + vbd + 10d² + 5y²`.
* **Automatic region** `fixedDirect_of_small`: for `v < 20`, `A = 4N_v ≤ (20−v)³q²`
  (i.e. `16A ≤ (20−v)³D²`) forces all three coordinate bounds for every representation.
* **Dyadic lift** `fixedDirect_lift`: a direct witness at `(D, s)` doubles to `(2D, 4s+15)`.
-/

namespace Tetrahedral

open Simplex

/-- **Direct three-centre certificate** (three pair identities). -/
theorem six_of_direct (r h u X y Z : ℕ) (hu : u ≤ h) (hX : X ≤ h + u) (hy : y ≤ h) (hZ : Z ≤ h - u)
    (hr : (r : ℤ) = 6 * tet h + 2 * h * u ^ 2 + (h + u) * X ^ 2 + h * y ^ 2 + ((h : ℤ) - u) * Z ^ 2) :
    SumOfAtMost 3 6 r := by
  have p1 := pair_choose (h + u) X hX
  have p2 := pair_choose h y hy
  have p3 := pair_choose (h - u) Z hZ
  have p0 := pair_choose h u hu
  have hhu : ((h - u : ℕ) : ℤ) = h - u := by push_cast [Nat.cast_sub hu]; ring
  have q1 : ((((h + u) + X + 1).choose 3 + ((h + u) - X + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h + u + 1).choose 3 : ℕ) : ℤ) + ((h : ℤ) + u) * X ^ 2 := by
    rw [p1]; push_cast; ring
  have q2 : (((h + y + 1).choose 3 + (h - y + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h + 1).choose 3 : ℕ) : ℤ) + h * y ^ 2 := by rw [p2]; push_cast; ring
  have q3 : ((((h - u) + Z + 1).choose 3 + ((h - u) - Z + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h - u + 1).choose 3 : ℕ) : ℤ) + ((h : ℤ) - u) * Z ^ 2 := by
    rw [p3]; push_cast; rw [hhu]
  have q0 : (((h + u + 1).choose 3 + (h - u + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h + 1).choose 3 : ℕ) : ℤ) + h * u ^ 2 := by rw [p0]; push_cast; ring
  have key : (r : ℤ) = (((h + u) + X + 1).choose 3 + ((h + u) - X + 1).choose 3
      + ((h + y + 1).choose 3 + (h - y + 1).choose 3)
      + (((h - u) + Z + 1).choose 3 + ((h - u) - Z + 1).choose 3) : ℕ) := by
    push_cast at q0 q1 q2 q3 ⊢
    simp only [tet] at hr
    push_cast at hr
    linear_combination hr - q1 - q2 - q3 - 2 * q0
  have hsum : r = List.sum (List.map tet [h + u + X, h + u - X, h + y, h - y,
      h - u + Z, h - u - Z]) := by
    have : r = ((h + u) + X + 1).choose 3 + ((h + u) - X + 1).choose 3
      + ((h + y + 1).choose 3 + (h - y + 1).choose 3)
      + (((h - u) + Z + 1).choose 3 + ((h - u) - Z + 1).choose 3) := by
      exact_mod_cast key
    rw [this]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tet]; ring
  rw [hsum]
  exact sumOfAtMost_tets 6 _ (by simp)

/-- The direct fixed-form condition at scale `D = 4q`, parameter `v`, residual quotient `s`. -/
def FixedDirect (q v s X y Z : ℕ) : Prop :=
  v ≤ 20 ∧ X ≤ 20 * q + q * v ∧ y ≤ 20 * q ∧ Z + q * v ≤ 20 * q ∧
    4 * ((s : ℤ) - 5 * ((20 * q : ℤ) ^ 2 - 1 + 2 * ((q : ℤ) * v) ^ 2))
      = (20 + (v : ℤ)) * X ^ 2 + 20 * y ^ 2 + (20 - (v : ℤ)) * Z ^ 2

theorem six_of_fixedDirect (q v s X y Z : ℕ) (hw : FixedDirect q v s X y Z) :
    SumOfAtMost 3 6 (s * (4 * q)) := by
  obtain ⟨hv, hX, hy, hZ, hA⟩ := hw
  have hu : q * v ≤ 20 * q := by nlinarith
  refine six_of_direct (s * (4 * q)) (20 * q) (q * v) X y Z hu (by omega) hy (by omega) ?_
  have h6 := six_mul_tet_int (20 * q)
  push_cast at h6 ⊢
  linear_combination q * hA - h6

/-- **Restricted** fixed-form condition, assembled through `six_of_witness`
(its signed parameter is our `d`, its unsigned one our `u = qv`). -/
theorem six_of_fixedRestricted (q v s b y : ℕ) (d : ℤ) (hb : b ≤ 20 * q) (hy : y ≤ 20 * q)
    (h1 : (d - (q * v : ℕ)).natAbs ≤ 20 * q - b) (h3 : (d + (q * v : ℕ)).natAbs ≤ 20 * q + b)
    (hN : (s : ℤ) - 5 * ((20 * q : ℤ) ^ 2 - 1 + 2 * ((q : ℤ) * v) ^ 2)
      = 10 * b ^ 2 + v * b * d + 10 * d ^ 2 + 5 * y ^ 2) :
    SumOfAtMost 3 6 (s * (4 * q)) := by
  refine six_of_witness (s * (4 * q)) (20 * q) b (q * v) y d hb hy h1 h3 ?_
  have h6 := six_mul_tet_int (20 * q)
  push_cast at h6 ⊢
  linear_combination 4 * q * hN - h6

/-- **Automatic region.** For `v + w = 20`, `w > 0`: if `A ≤ w³q²`, every representation
`A = (20+v)X² + 20y² + wZ²` satisfies the three coordinate bounds. -/
theorem fixedDirect_bounds (q v w X y Z A : ℕ) (hvw : v + w = 20) (hw : 0 < w)
    (hA : (20 + v) * X ^ 2 + 20 * y ^ 2 + w * Z ^ 2 = A) (hs : A ≤ w ^ 3 * q ^ 2) :
    X ≤ 20 * q + q * v ∧ y ≤ 20 * q ∧ Z + q * v ≤ 20 * q := by
  have hw20 : w ≤ 20 := by omega
  have hw3 : w ^ 3 * q ^ 2 ≤ (20 + v) * (w * q) ^ 2 := by
    have : w * (w ^ 2 * q ^ 2) ≤ (20 + v) * (w ^ 2 * q ^ 2) := Nat.mul_le_mul_right _ (by omega)
    calc w ^ 3 * q ^ 2 = w * (w ^ 2 * q ^ 2) := by ring
      _ ≤ (20 + v) * (w ^ 2 * q ^ 2) := this
      _ = (20 + v) * (w * q) ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (20 + v) * X ^ 2 ≤ (20 + v) * (w * q) ^ 2 := by nlinarith
    have h2 : X ^ 2 ≤ (w * q) ^ 2 := Nat.le_of_mul_le_mul_left h1 (by omega)
    have h3 : X ≤ w * q := (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
    have : w * q ≤ 20 * q + q * v := by nlinarith
    omega
  · have hw8 : w ^ 3 ≤ 8000 := by
      calc w ^ 3 ≤ 20 ^ 3 := Nat.pow_le_pow_left hw20 3
        _ = 8000 := by norm_num
    have h1 : 20 * y ^ 2 ≤ 20 * (20 * q) ^ 2 := by
      have : w ^ 3 * q ^ 2 ≤ 8000 * q ^ 2 := Nat.mul_le_mul_right _ hw8
      nlinarith
    have h2 : y ^ 2 ≤ (20 * q) ^ 2 := Nat.le_of_mul_le_mul_left h1 (by norm_num)
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
  · have h1 : w * Z ^ 2 ≤ w * (w * q) ^ 2 := by
      have : w ^ 3 * q ^ 2 = w * (w * q) ^ 2 := by ring
      nlinarith
    have h2 : Z ^ 2 ≤ (w * q) ^ 2 := Nat.le_of_mul_le_mul_left h1 hw
    have h3 : Z ≤ w * q := (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
    have : w * q + q * v = 20 * q := by rw [← hvw]; ring
    omega

/-- **Dyadic lift**: a direct witness at `(D, s)` gives one at `(2D, 4s + 15)`. -/
theorem fixedDirect_lift (q v s X y Z : ℕ) (hw : FixedDirect q v s X y Z) :
    FixedDirect (2 * q) v (4 * s + 15) (2 * X) (2 * y) (2 * Z) := by
  obtain ⟨hv, hX, hy, hZ, hA⟩ := hw
  refine ⟨hv, by nlinarith, by omega, by nlinarith, ?_⟩
  push_cast
  linear_combination 4 * hA

/-- **Class-number-one subclass `v = 0`** (all scales): `N_0 = 5M`, `M ≤ h²`, `M ≠ 4^e(8l+7)`. -/
theorem six_of_v0 (q s M : ℕ) (hN : (s : ℤ) - 5 * ((20 * q : ℤ) ^ 2 - 1) = 5 * M)
    (hMh : M ≤ (20 * q) ^ 2) (hM : ∀ e l : ℕ, M ≠ 4 ^ e * (8 * l + 7)) :
    SumOfAtMost 3 6 (s * (4 * q)) := by
  obtain ⟨X, y, Z, hXYZ⟩ := ThreeSquares.legendre M hM
  have hb : ∀ t : ℕ, t ^ 2 ≤ M → t ≤ 20 * q := fun t ht =>
    (Nat.pow_le_pow_iff_left (by norm_num)).mp (le_trans ht hMh)
  refine six_of_fixedDirect q 0 s X y Z ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have := hb X (by nlinarith); simpa using this
  · exact hb y (by nlinarith)
  · have := hb Z (by nlinarith); simpa using this
  · have h' : ((X : ℤ) ^ 2 + y ^ 2 + Z ^ 2) = M := by exact_mod_cast hXYZ
    push_cast; linear_combination 4 * hN - 20 * h'

lemma tet_zmod5 (k : ℕ) : (tet k : ZMod 5) = 0 ∨ (tet k : ZMod 5) = 1 ∨ (tet k : ZMod 5) = 4 := by
  have h := six_mul_tet_int k
  have h5 : ((6 * (tet k : ℤ) : ℤ) : ZMod 5) = (((k : ℤ) ^ 3 - k : ℤ) : ZMod 5) := by rw [h]
  push_cast at h5
  have e6 : (6 : ZMod 5) = 1 := rfl
  rw [e6, one_mul] at h5
  rw [h5]
  generalize (k : ZMod 5) = z
  fin_cases z <;> decide

/-- **Mod-5 obstruction at the original `n` level.** If `n ≡ 2, 3 (mod 5)` then for *every*
seventh index `k`, every scale `4q` and every residual quotient `s` with `n = s·4q + tet k`,
the direct fixed-form condition fails for `v ∈ {0, 5, 10, 15}` (these are all `v` whose form
has content divisible by 5, including the two class-number-one forms `v = 0, 10`). -/
theorem fixedDirect_mod5_obstruction (n k q s v X y Z : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3)
    (hv : v = 0 ∨ v = 5 ∨ v = 10 ∨ v = 15) (hsum : n = s * (4 * q) + tet k) :
    ¬ FixedDirect q v s X y Z := by
  rintro ⟨-, -, -, -, hA⟩
  have hA5 := congrArg (Int.cast : ℤ → ZMod 5) hA
  push_cast at hA5
  have hv5 : (v : ZMod 5) = 0 := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have h20 : (20 : ZMod 5) = 0 := by decide
  have h5' : (5 : ZMod 5) = 0 := by decide
  rw [hv5, h20, h5'] at hA5
  have h4 : (4 : ZMod 5) * s = 0 := by linear_combination hA5
  have hs : (s : ZMod 5) = 0 := by
    calc (s : ZMod 5) = (16 : ZMod 5) * s := by rw [show (16 : ZMod 5) = 1 from rfl, one_mul]
      _ = 4 * (4 * s) := by ring
      _ = 0 := by rw [h4, mul_zero]
  have hn5 : (n : ZMod 5) = tet k := by rw [hsum]; push_cast; rw [hs]; ring
  have hnn : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod n 5).symm
  rcases hn with h' | h' <;> rw [h'] at hnn <;> rcases tet_zmod5 k with h | h | h <;>
    rw [hn5, h] at hnn <;> revert hnn <;> decide

/-- Regression at `D = 8`, `v = 4`, `s = 12064`: indices 58, 38, 45, 35, 58, 6. -/
theorem fixedDirect_regression : SumOfAtMost 3 6 (12064 * (4 * 2)) :=
  six_of_fixedDirect 2 4 12064 10 5 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Its dyadic lift: `D = 16`, `s = 4·12064 + 15`. -/
theorem fixedDirect_regression_lift : SumOfAtMost 3 6 (48271 * (4 * 4)) :=
  six_of_fixedDirect 4 4 48271 20 10 52
    (fixedDirect_lift 2 4 12064 10 5 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)

end Tetrahedral
