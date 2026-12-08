import Proofs.Uniform.CoveragePilot
import Proofs.Tetrahedral

/-! Compact, disjoint horizontal-strip certificate for the equal-centre row.
The endpoint functions generate a conservative inner approximation to the
cubic band, so there is no externally trusted data for this slice. -/
namespace Tetrahedral.CoverageStrips

open Simplex CoveragePilot

/-- 6 times the cube of the horizontal denominator after rescaling by 8. -/
private def S : ℕ := 6 * 4096^3

def stripLo (x : ℕ) : ℕ :=
  max 32768 ((64*(S+(x+1)^3)+S-1)/S)

def stripHi (x : ℕ) : ℕ :=
  (64*(1999*S+1000*x^3))/(1000*S)

private theorem ceil_mul (a d : ℕ) (hd : 0 < d) :
    a ≤ ((a+d-1)/d)*d := by
  let k := a+d-1
  have h := Nat.mod_add_div k d
  have hm := Nat.mod_lt k hd
  have e : k+1 = a+d := by dsimp [k]; omega
  change a ≤ k/d*d
  rw [Nat.mul_comm]
  omega

private theorem low_endpoint (x : ℕ) :
    0 ≤ (stripLo x : ℚ)/64 - 1 - (((x : ℚ)+1)/4096)^3/6 := by
  have h := ceil_mul (64*(S+(x+1)^3)) S (by decide)
  have he : 64*(S+(x+1)^3) ≤ stripLo x*S :=
    h.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have ee : 64*((S : ℚ)+((x : ℚ)+1)^3) ≤ (stripLo x : ℚ)*S := by exact_mod_cast he
  norm_num [S] at ee ⊢
  linarith

private theorem high_endpoint (x : ℕ) :
    (stripHi x : ℚ)/64 - 1 - ((x : ℚ)/4096)^3/6 ≤ 1 - 1/1000 := by
  have h := Nat.div_mul_le_self (64*(1999*S+1000*x^3)) (1000*S)
  change stripHi x * (1000*S) ≤ 64*(1999*S+1000*x^3) at h
  have e : (stripHi x : ℚ)*(1000*(S : ℚ)) ≤ 64*(1999*(S : ℚ)+1000*(x : ℚ)^3) := by
    exact_mod_cast h
  norm_num [S] at e ⊢
  linarith

/-- One complete unit-width strip in the same normalized grid. -/
theorem strip_sound (x n r g : ℕ) (hx : x < 131072) (hg : 512 ≤ g) (hg8 : 8 ∣ g)
    (rlo : x*g ≤ 4096*r) (rhi : 4096*r < (x+1)*g)
    (nlo : stripLo x*g^3 ≤ 64*n) (nhi : 64*n < stripHi x*g^3)
    (hmod : Nat.ModEq (8*g) (auditTet r) n) : SumOfAtMost 3 7 n := by
  have gp : (0 : ℚ) < g := by exact_mod_cast (show 0 < g by omega)
  have rglo : (x : ℚ)*g ≤ 4096*r := by exact_mod_cast rlo
  have rghi : (4096:ℚ)*r ≤ ((x : ℚ)+1)*g := by exact_mod_cast rhi.le
  have nglo : (stripLo x : ℚ)*(g : ℚ)^3 ≤ 64*n := by exact_mod_cast nlo
  have nghi : (64:ℚ)*n ≤ (stripHi x : ℚ)*(g : ℚ)^3 := by exact_mod_cast nhi.le
  have hxq : (x : ℚ) ≤ 131071 := by exact_mod_cast (show x ≤ 131071 by omega)
  apply row111_box n r g hg hg8 ((x : ℚ)/4096) (((x : ℚ)+1)/4096)
    ((stripLo x : ℚ)/64) ((stripHi x : ℚ)/64) (by positivity) (by linarith)
    _ _ _ _ (low_endpoint x) (high_endpoint x) hmod
  · apply (le_div_iff₀ gp).2
    linarith
  · apply (div_le_iff₀ gp).2
    linarith
  · apply (le_div_iff₀ (pow_pos gp 3)).2
    linarith
  · apply (div_le_iff₀ (pow_pos gp 3)).2
    linarith

/-- The even singleton may be shifted by twice the dyadic modulus. -/
theorem dyadic_period (k r : ℕ) :
    Nat.ModEq (2^k) (auditTet r) (auditTet (r + 2*(2^k))) := by
  let h : ℕ := 2^k
  have q₀ : 6*(auditTet r : ℤ) = (r : ℤ)^3-r :=
    six_mul_tet_int r
  have q₁ : 6*(auditTet (r+2*h) : ℤ) = ((r : ℤ)+2*h)^3-((r : ℤ)+2*h) := by
    have e := six_mul_tet_int (r+2*h)
    change 6*(auditTet (r+2*h) : ℤ) = _ at e
    simpa using e
  have he : 3*((auditTet (r+2*h) : ℤ)-auditTet r) =
      (h : ℤ)*(3*(r : ℤ)^2+6*r*h+4*(h : ℤ)^2-1) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination q₁-q₀
  have hc : IsCoprime (h : ℤ) (3:ℤ) := by
    have hb : IsCoprime (2:ℤ) (3:ℤ) := ⟨-1,1,by norm_num⟩
    simpa [h] using (hb.pow_left (m := k))
  apply Nat.modEq_iff_dvd.mpr
  change (h : ℤ) ∣ (auditTet (r+2*h) : ℤ)-auditTet r
  apply hc.dvd_of_dvd_mul_right
  rw [mul_comm,he]
  exact dvd_mul_right _ _

/-- Shift the singleton by 2h, wrapping the horizontal coordinate by
    65536 grid units. The cutoff is the checkpoint's h ≥ 2^26. -/
theorem shifted_strip (m n r x : ℕ) (hm : 23 ≤ m)
    (hx : x < 53540)
    (rlo : x*2^m ≤ 4096*r) (rhi : 4096*r < (x+1)*2^m)
    (nlo : stripLo (65536+x)*(2^m)^3 ≤ 64*n)
    (nhi : 64*n < min 262144 (stripHi (65536+x))*(2^m)^3)
    (hmod : Nat.ModEq (2^(m+3)) (auditTet r) n) : SumOfAtMost 3 7 n := by
  let g : ℕ := 2^m
  have hg : 512 ≤ g := by
    have he : (2:ℕ)^9 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    exact he
  have hg8 : 8 ∣ g := by
    simpa using (pow_dvd_pow (2:ℕ) (show 3 ≤ m by omega))
  have hgH : (2:ℕ)^(m+3) = 8*g := by
    rw [pow_add]
    norm_num
    dsimp [g]
    ring
  have hs := dyadic_period (m+3) r
  rw [hgH] at hs hmod
  have HT : Nat.ModEq (8*g) (auditTet (r+2*(8*g))) n := hs.symm.trans hmod
  have hl : (65536+x)*g ≤ 4096*(r+2*(8*g)) := by
    have e : (65536+x)*g = x*g+65536*g := by ring
    rw [e]
    calc
      _ ≤ 4096*r+65536*g := Nat.add_le_add_right rlo _
      _ = _ := by ring
  have hh : 4096*(r+2*(8*g)) < (65536+x+1)*g := by
    have e : (65536+x+1)*g = (x+1)*g+65536*g := by ring
    rw [e,show 4096*(r+2*(8*g)) = 4096*r+65536*g by ring]
    exact Nat.add_lt_add_right rhi _
  exact strip_sound _ n _ g (by omega) hg hg8 hl hh nlo
    (nhi.trans_le (Nat.mul_le_mul_right _ (min_le_right _ _))) HT

/-- Each column is visited exactly once; natural subtraction contributes
zero for empty columns. The count is reduced in the Lean kernel. -/
def stripCellCount : ℕ :=
  (List.range 6069).foldl (fun acc i =>
    acc + (stripHi (59467+i)-stripLo (59467+i))) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem stripCellCount_eq : stripCellCount = 369793 := by decide +kernel

/-- The shifted columns have horizontal coordinates 0 through 53539;
    they are disjoint from the original family's 59467 through 65535. -/
def shiftedCellCount : ℕ :=
  (List.range 10).foldl (fun acc block =>
    (List.range 5354).foldl (fun s i =>
      let x := 65536 + 5354*block+i
      s + (min 262144 (stripHi x)-stripLo x)) acc) 0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem shiftedCellCount_eq : shiftedCellCount = 3150961 := by decide +kernel

theorem combinedCellCount_eq : stripCellCount + shiftedCellCount = 3520754 := by
  rw [stripCellCount_eq, shiftedCellCount_eq]

#print axioms dyadic_period
#print axioms shifted_strip
#print axioms combinedCellCount_eq
#print axioms strip_sound
#print axioms stripCellCount_eq

end Tetrahedral.CoverageStrips
