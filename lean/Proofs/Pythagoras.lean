import Mathlib

/-!
# Twierdzenie Pitagorasa / The Pythagorean theorem

Three formulations, from most abstract to most elementary.
-/

open EuclideanGeometry InnerProductGeometry Real

/-! ## 1. Vectors: if `x ⟂ y` then `‖x + y‖² = ‖x‖² + ‖y‖²`

Proved from scratch by expanding the inner product, in any real inner product space. -/
theorem pythagoras_vectors {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [@norm_add_sq_real, h]
  ring

/-! ## 2. Triangle ABC with a right angle at C: `|AB|² = |AC|² + |BC|²`

Points in any Euclidean space (plane, 3-space, …). The angle `∠ A C B` is measured at `C`. -/
theorem pythagoras_triangle {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : ∠ A C B = π / 2) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2 := by
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).mpr h
  -- Mathlib states it as `d * d`; rewrite our `d ^ 2` into that form.
  simp only [sq]
  exact this

/-! ## 3. Classic "rearrangement" proof

A square of side `a + b` holds four copies of the right triangle (legs `a`, `b`,
hypotenuse `c`) around a tilted square of side `c`. Comparing areas:
`(a + b)² = c² + 4 · (a·b/2)`, hence `a² + b² = c²`. -/
theorem pythagoras_rearrangement (a b c : ℝ)
    (area : (a + b) ^ 2 = c ^ 2 + 4 * (a * b / 2)) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  nlinarith [area]

/-! ## 4. Plane coordinates: legs along the axes -/
theorem pythagoras_plane (a b : ℝ) :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[a, b] = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, sq_abs]

/-- Sanity check: the 3-4-5 triangle. -/
example : √((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)
