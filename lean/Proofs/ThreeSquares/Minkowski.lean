import Mathlib

/-!
# Minkowski's convex body theorem, specialised to ellipsoids in ℝ³

If a linear map `M : ℝ³ → ℝ³` satisfies `8 · |det M| < (4π/3) r³`, then some nonzero
integer vector `v` has `‖M v‖² < r²`. This is the geometry-of-numbers step of Ankeny's proof
of the three-square theorem.
-/

open MeasureTheory Module

namespace ThreeSquares

theorem exists_int_vec_sum_sq_lt (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hM : LinearMap.det M ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : 8 * |LinearMap.det M| < r ^ 3 * (Real.pi * 4 / 3)) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ ∑ i, (M (fun j => (v j : ℝ)) i) ^ 2 < r ^ 2 := by
  classical
  set b := Pi.basisFun ℝ (Fin 3)
  set L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hfund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable L := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  -- the ellipsoid  s = { x : ‖M x‖ < r }
  set T : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  set s : Set (Fin 3 → ℝ) := (T.comp M) ⁻¹' Metric.ball 0 r
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simpa [s] using hx
  have hconv : Convex ℝ s := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage _
  have hball : volume ((WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      Metric.ball 0 r) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin 3 → ℝ) < volume s := by
    have hs : s = M ⁻¹' ((WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        Metric.ball 0 r) := rfl
    rw [hs, Measure.addHaar_preimage_linearMap volume hM, hball, EuclideanSpace.volume_ball_fin_three,
      ZSpan.volume_fundamentalDomain]
    have hdet : (Matrix.of b).det = 1 := by
      have hone : Matrix.of b = 1 := by
        ext i j
        simp [b, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hone, Matrix.det_one]
    rw [hdet, abs_one, Module.finrank_fin_fun, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), abs_inv]
    have hpos : 0 < |LinearMap.det M| := abs_pos.mpr hM
    rw [lt_inv_mul_iff₀ hpos]
    linarith
  obtain ⟨⟨x, hx⟩, hne, hmem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv hvol
  have hint : ∀ i, ∃ n : ℤ, x i = n := by
    intro i
    have := (b.mem_span_iff_repr_mem ℤ x).mp hx i
    obtain ⟨n, hn⟩ := this
    exact ⟨n, by simpa [b] using hn.symm⟩
  choose v hv using hint
  have hxv : x = fun j => (v j : ℝ) := funext hv
  refine ⟨v, ?_, ?_⟩
  · intro h0
    apply hne
    ext i
    simp [hxv, h0]
  · have hn : ‖T (M x)‖ < r := by simpa [s] using hmem
    have hsq : ‖T (M x)‖ ^ 2 < r ^ 2 := by
      exact pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [T, hxv] using hsq

end ThreeSquares
