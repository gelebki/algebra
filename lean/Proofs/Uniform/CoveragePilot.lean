import Proofs.Uniform.NaturalBoxClosure
import Proofs.ThreeSquares.Legendre
import Proofs.Tetrahedral

/-! A kernel-checked rectangle from the 84.1014% computational checkpoint.
Rectangles use (r/h,n/h^3) on the grid with denominator 32768, here h=8g. -/
namespace Tetrahedral.CoveragePilot

open Simplex NaturalBox

/-- The normalized horizontal coordinate is well-defined for every input:
    the even singleton congruence has exactly one canonical representative. -/
theorem canonical_even (k n : ℕ) :
    ∃! t : Fin (2^k), Nat.ModEq (2^k) (auditTet (2*t.val)) n := by
  let f : Fin (2^k) → Fin (2^k) := fun t =>
    ⟨auditTet (2*t.val) % 2^k, Nat.mod_lt _ (by positivity)⟩
  have hf : Function.Injective f := by
    intro x y he
    have hh : Nat.ModEq (2^k) (auditTet (2*x.val)) (auditTet (2*y.val)) := congrArg Fin.val he
    have hd := Nat.modEq_iff_dvd.mp hh
    have hX : 3 * (auditTet (2*x.val) : ℤ) = 4*(x.val : ℤ)^3-x.val := by
      have hh := six_mul_tet_int (2*x.val)
      change 6*(auditTet (2*x.val) : ℤ) = _ at hh
      push_cast at hh
      apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
      linear_combination hh
    have hY : 3 * (auditTet (2*y.val) : ℤ) = 4*(y.val : ℤ)^3-y.val := by
      have hh := six_mul_tet_int (2*y.val)
      change 6*(auditTet (2*y.val) : ℤ) = _ at hh
      push_cast at hh
      apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
      linear_combination hh
    let S : ℤ := (y.val : ℤ)^2+y.val*x.val+(x.val : ℤ)^2
    have hfct : 3*((auditTet (2*y.val) : ℤ)-auditTet (2*x.val)) =
        ((y.val : ℤ)-x.val)*(4*S-1) := by
      dsimp [S]
      linear_combination hY-hX
    have h3 := dvd_mul_of_dvd_right hd (3:ℤ)
    rw [hfct] at h3
    have hc : IsCoprime ((2:ℤ)^k) (4*S-1) := by
      apply IsCoprime.pow_left
      exact ⟨2*S,-1,by ring⟩
    push_cast at h3
    have hx : Nat.ModEq (2^k) x.val y.val := Nat.modEq_iff_dvd.mpr (by
      push_cast
      exact hc.dvd_of_dvd_mul_right h3)
    apply Fin.ext
    have hr := hx
    dsimp [Nat.ModEq] at hr
    simpa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hr
  let nn : Fin (2^k) := ⟨n % 2^k, Nat.mod_lt _ (by positivity)⟩
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hf nn
  refine ⟨t, congrArg Fin.val ht, fun j hj => hf ?_⟩
  apply Fin.ext
  exact hj.trans (congrArg Fin.val ht).symm

/-- A reusable equal-centre row with geometric endpoints and a singleton
    congruence. It needs no regular-form table: just Legendre's theorem. -/
theorem row111_box (n r g : ℕ) (gmin : 512 ≤ g) (g8 : 8 ∣ g)
    (wlo whi vlo vhi : ℚ) (wlo0 : 0 ≤ wlo) (whi128 : whi ≤ 128)
    (hwlo : wlo ≤ (r : ℚ) / g) (hwhi : (r : ℚ) / g ≤ whi)
    (hvlo : vlo ≤ (n : ℚ) / (g : ℚ)^3) (hvhi : (n : ℚ) / (g : ℚ)^3 ≤ vhi)
    (bottom : 0 ≤ vlo - 1 - whi^3/6)
    (top : vhi - 1 - wlo^3/6 ≤ 1 - 1/1000)
    (hmod : Nat.ModEq (8*g) (auditTet r) n) :
    SumOfAtMost 3 7 n := by
  obtain ⟨R, hR⟩ := Nat.modEq_iff_dvd.mp hmod
  push_cast at hR
  let M : ℤ := 8*R - (g : ℤ)^2 + 1
  have hQ : 6 * (auditTet r : ℤ) = (r : ℤ)^3-r :=
    six_mul_tet_int r
  have eqI : 6*(n : ℤ) = (r : ℤ)^3-r + 6*(g : ℤ)^3 - 6*(g : ℤ) + 6*(g : ℤ)*M := by
    dsimp [M]
    linear_combination 6*hR + hQ
  have eqQ' : 6*(n : ℚ) = (r : ℚ)^3-r + 6*(g : ℚ)^3 - 6*(g : ℚ) + 6*(g : ℚ)*M := by
    exact_mod_cast eqI
  have eqQ : (n : ℚ) = ((r : ℚ)^3-r)/6 + 1*(g : ℚ)^3 - 1*(g : ℚ) + (g : ℚ)*M := by
    linear_combination eqQ'/6
  have hg : (512 : ℚ) ≤ g := by exact_mod_cast gmin
  have hgp : (0 : ℚ) < g := by linarith
  have rlim : (r : ℚ) ≤ 128*(g : ℚ) := (div_le_iff₀ hgp).mp (hwhi.trans whi128)
  obtain ⟨hl,hu⟩ := cell_bounds n r g 1 1 M vlo vhi wlo whi 0 1 hg (by positivity) rlim
    (by norm_num) (by norm_num) eqQ hvlo hvhi wlo0 hwlo hwhi bottom top
  have hm0q : 0 ≤ (M : ℚ) := by simpa using (le_div_iff₀ (sq_pos_of_pos hgp)).mp hl
  have hm1q : (M : ℚ) ≤ (g : ℚ)^2 := by
    simpa using (div_le_iff₀ (sq_pos_of_pos hgp)).mp hu
  have hm0 : 0 ≤ M := by exact_mod_cast hm0q
  let m := M.toNat
  have hmcast : (m : ℤ) = M := Int.toNat_of_nonneg hm0
  have hlim : m ≤ g^2 := by
    have hu' : (m : ℚ) ≤ (g : ℚ)^2 := by exact_mod_cast (show (m : ℤ) ≤ (g : ℤ)^2 by
      rw [hmcast]; exact_mod_cast hm1q)
    exact_mod_cast hu'
  have hm1 : m % 8 = 1 := by
    have hd : (8:ℤ) ∣ M - 1 := by
      obtain ⟨d,hd⟩ := g8
      have hd' : (g : ℤ) = 8*(d : ℤ) := by exact_mod_cast hd
      refine ⟨R-8*(d : ℤ)^2, ?_⟩
      dsimp [M]
      rw [hd']
      ring
    have he := (Int.modEq_iff_dvd.mpr hd : (1:ℤ) ≡ M [ZMOD 8]).eq
    rw [← hmcast] at he
    omega
  have hleg := legendre_eligible_of_stripped m m 0 (by simp) (by omega) (by omega)
  obtain ⟨x,y,z,hxyz⟩ := ThreeSquares.legendre m hleg
  have hb (t : ℕ) (ht : t^2 ≤ m) : t ≤ g :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (ht.trans hlim)
  let s : Shot n := {
    row := .row111
    g := g
    singleton := r
    residual := n-auditTet r
    M := m
    hsplit := by
      have hnr : (auditTet r : ℤ) ≤ n := by
        have hgI : (512 : ℤ) ≤ g := by exact_mod_cast gmin
        have hg3 : (g : ℤ)^3 ≥ g := by nlinarith [sq_nonneg ((g:ℤ)-1)]
        have hprod : 0 ≤ (g : ℤ)*M := mul_nonneg (by positivity) hm0
        linarith [eqI, hQ, hprod]
      have hnr' : auditTet r ≤ n := by exact_mod_cast hnr
      omega
    hres := by
      have hnr : (auditTet r : ℤ) ≤ n := by
        have hgI : (512 : ℤ) ≤ g := by exact_mod_cast gmin
        have hg3 : (g : ℤ)^3 ≥ g := by nlinarith [sq_nonneg ((g:ℤ)-1)]
        have hprod : 0 ≤ (g : ℤ)*M := mul_nonneg (by positivity) hm0
        linarith [eqI, hQ, hprod]
      have hnr' : auditTet r ≤ n := by exact_mod_cast hnr
      simp only [Nat.cast_sub hnr', Row.A, Row.B, Nat.cast_one, one_mul, hmcast]
      dsimp [M]; linear_combination hR }
  apply seven_of_shot s
  change Row.row111.Witness g m
  refine ⟨x,y,z,?_,?_,?_,?_⟩
  · simpa using hb x (by nlinarith)
  · simpa [Row.b] using hb y (by nlinarith)
  · simpa [Row.c] using hb z (by nlinarith)
  · simp only [Row.b, Row.c, Nat.cast_one, one_mul]
    exact_mod_cast hxyz.symm

/-- A 19 by 32 subrectangle of a rectangle accepted in the fresh sweep.
    The input singleton congruence is the defining grid-coordinate relation. -/
theorem checkpoint_rectangle (n r g : ℕ) (hg : 512 ≤ g) (hg8 : 8 ∣ g)
    (rlo : 59940*g ≤ 4096*r) (rhi : 4096*r < 59959*g)
    (nlo : 33523*g^3 ≤ 64*n) (nhi : 64*n < 33555*g^3)
    (hmod : Nat.ModEq (8*g) (auditTet r) n) : SumOfAtMost 3 7 n := by
  have gp : (0 : ℚ) < g := by exact_mod_cast (show 0 < g by omega)
  have rglo : (59940:ℚ)*g ≤ 4096*r := by exact_mod_cast rlo
  have rghi : (4096:ℚ)*r ≤ 59959*g := by exact_mod_cast rhi.le
  have nglo : (33523:ℚ)*(g : ℚ)^3 ≤ 64*n := by exact_mod_cast nlo
  have nghi : (64:ℚ)*n ≤ 33555*(g : ℚ)^3 := by exact_mod_cast nhi.le
  apply row111_box n r g hg hg8 (59940/4096) (59959/4096) (33523/64) (33555/64)
    (by norm_num) (by norm_num) _ _ _ _ (by norm_num) (by norm_num) hmod
  · apply (le_div_iff₀ gp).2
    linarith
  · apply (div_le_iff₀ gp).2
    linarith
  · apply (le_div_iff₀ (pow_pos gp 3)).2
    linarith
  · apply (div_le_iff₀ (pow_pos gp 3)).2
    linarith

#print axioms canonical_even
#print axioms checkpoint_rectangle

end Tetrahedral.CoveragePilot
