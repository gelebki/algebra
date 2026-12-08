import Proofs.Uniform.NaturalBoxSelectorSound
import Proofs.Uniform.HarmonicBox

/-! Exact interfaces for closing the seven-term proof.
These are conditional theorems with ordinary arguments, not additional axioms. -/

namespace Tetrahedral.NaturalBox

open Simplex

inductive Row where
  | row111
  | row114
  | row144

namespace Row

def b : Row → ℕ
  | row111 | row114 => 1
  | row144 => 4

def c : Row → ℕ
  | row111 => 1
  | row114 | row144 => 4

def A : Row → ℕ
  | row111 => 1
  | row114 => 22
  | row144 => 43

def B : Row → ℕ
  | row111 => 1
  | row114 => 2
  | row144 => 3

def cap (row : Row) (g M : ℕ) : Prop :=
  match row with
  | row111 => 2*M ≤ 5*g^2
  | row114 => M ≤ 64*g^2
  | row144 => M ≤ 76*g^2

def parity (row : Row) (M : ℕ) : Prop :=
  match row with
  | row111 => True
  | row114 => M % 8 ≠ 3
  | row144 => M % 4 = 0 ∨ M % 4 = 1

def Witness (row : Row) (g M : ℕ) : Prop :=
  ∃ x y z : ℤ, x.natAbs ≤ g ∧ y.natAbs ≤ row.b*g ∧ z.natAbs ≤ row.c*g ∧
    (M : ℤ) = x^2 + row.b*y^2 + row.c*z^2

end Row

/-- A shot with a valid singleton and an exact quotient; all data is integral. -/
structure Shot (n : ℕ) where
  row : Row
  g : ℕ
  singleton : ℕ
  residual : ℕ
  M : ℕ
  hsplit : auditTet singleton + residual = n
  hres : (residual : ℤ) = row.A*(g : ℤ)^3 - row.B*g + (g : ℤ)*M

theorem seven_of_shot {n : ℕ} (s : Shot n) (hw : s.row.Witness s.g s.M) :
    SumOfAtMost 3 7 n := by
  obtain ⟨x,y,z,hx,hy,hz,hq⟩ := hw
  rw [← s.hsplit]
  apply seven_of_bounded_centres s.residual s.singleton s.g 1 s.row.b s.row.c x y z
    (by simpa using hx) hy hz
  have hr := s.hres
  -- Clearing the small constants is more direct than using integer division.
  have hA' : 3 * (s.row.A : ℤ) = 1 + (s.row.b : ℤ)^3 + (s.row.c : ℤ)^3 := by
    cases s.row <;> decide
  have hB : 3 * (s.row.B : ℤ) = 1 + s.row.b + s.row.c := by
    cases s.row <;> decide
  push_cast
  push_cast at hr hq hA' hB
  linear_combination 3*hr + 3*(s.g : ℤ)*hq + ((s.g : ℤ)^3)*hA' - (s.g : ℤ)*hB

/-- The arithmetic and geometry output needed from the finite grid selector.
The elementary branch already carries its witness. -/
def SelectorObligation : Prop :=
  ∀ n k : ℕ, 14 ≤ k → (2^k)^3 ≤ n → n < 8*(2^k)^3 →
    ∃ s : Shot n, s.row.Witness s.g s.M ∨
      ∃ e m : ℕ,
        0 < s.g ∧ s.row.cap s.g s.M ∧ s.row.parity s.M ∧
        s.M = 4^e*m ∧ m % 4 ≠ 0 ∧ m % 8 ≠ 7 ∧
        (2^k)^2 ≤ 32*m ∧
        (27*(2^k)^3 ≤ 8*n → (2^k)^2 ≤ 2*m)

/-- A sufficient bounded-representation estimate; a uniform one-sided
positive weighted count is one way of proving it. -/
def BoxObligation : Prop :=
  ∀ (row : Row) (g M e m : ℕ),
    0 < g → row.cap g M → row.parity M →
    M = 4^e*m → m % 4 ≠ 0 → m % 8 ≠ 7 → 2^97 ≤ m → row.Witness g M

def FiniteObligation : Prop := ∀ n < overlapStart, SumOfAtMost 3 7 n

/-- The actual desired conclusion, reduced to the three open obligations. -/
theorem seven_all_of_obligations (hfinite : FiniteObligation)
    (hselect : SelectorObligation) (hbox : BoxObligation) :
    ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hn : n < overlapStart
  · exact hfinite n hn
  obtain ⟨k,hlo,hhi,hphase⟩ := band_overlap n (by omega)
  have hk : 14 ≤ k := by rcases hphase with h | ⟨h,_⟩ <;> omega
  obtain ⟨s,hw | ⟨e,m,hg,hc,hpar,hM,hm4,hm8,hfloor,hupper⟩⟩ :=
    hselect n k hk hlo hhi
  · exact seven_of_shot s hw
  · have hm : 2^97 ≤ m := overlap_norm k m (hphase.imp
      (fun h => ⟨h,hfloor⟩) (fun ⟨h,hh⟩ => ⟨h,hupper hh⟩))
    exact seven_of_shot s (hbox s.row s.g s.M e m hg hc hpar hM hm4 hm8 hm)

def KernelBoxObligation : Prop :=
  ∀ (row : Row) (g M e m : ℕ),
    0 < g → row.cap g M → row.parity M →
    M = 4^e*m → m % 4 ≠ 0 → m % 8 ≠ 7 → 2^55 ≤ m → row.Witness g M

def KernelFiniteObligation : Prop := ∀ n < kernelOverlapStart, SumOfAtMost 3 7 n

/-- The same assembly using the smaller cutoff that overlaps the Lean finite bridge. -/
theorem seven_all_of_kernel_obligations (hfinite : KernelFiniteObligation)
    (hselect : SelectorObligation) (hbox : KernelBoxObligation) :
    ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hn : n < kernelOverlapStart
  · exact hfinite n hn
  obtain ⟨k,hlo,hhi,hphase⟩ := kernel_band_overlap n (by omega)
  have hk : 14 ≤ k := by rcases hphase with h | ⟨h,_⟩ <;> omega
  obtain ⟨s,hw | ⟨e,m,hg,hc,hpar,hM,hm4,hm8,hfloor,hupper⟩⟩ :=
    hselect n k hk hlo hhi
  · exact seven_of_shot s hw
  · have hm : 2^55 ≤ m := kernel_overlap_norm k m (hphase.imp
      (fun h => ⟨h,hfloor⟩) (fun ⟨h,hh⟩ => ⟨h,hupper hh⟩))
    exact seven_of_shot s (hbox s.row s.g s.M e m hg hc hpar hM hm4 hm8 hm)

#print axioms seven_all_of_kernel_obligations

#print axioms seven_of_shot
#print axioms seven_all_of_obligations

end Tetrahedral.NaturalBox
