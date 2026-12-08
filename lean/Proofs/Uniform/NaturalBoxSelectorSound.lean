import Mathlib
import Proofs.SimplexCore

/-! Arithmetic and assembly lemmas for the natural-box selector.
The finite grid and bounded-witness existence are separate proof obligations. -/

namespace Tetrahedral.NaturalBox

open Simplex

/-- Monic numerator of the tetrahedral polynomial, without division. -/
def cubeNum (x : ℤ) := x ^ 3 - x

/-- Exact, scaled quotient residue. The hypotheses are the singleton
and residual equations after clearing denominators. -/
theorem quotient_scaled_mod (P p d l j r r₀ n R M A B : ℤ)
    (hp : p ≠ 0) (hdiv : P ∣ p) (hr : r = r₀ + 2 * p * j)
    (hn : 6 * n = cubeNum r₀ + 6 * (p * l * R))
    (hM : 6 * n = cubeNum r + 6 * (d * p * (A * (d * p)^2 - B + M))) :
    3 * d * M ≡ 3 * l * R - j * (3 * r₀ ^ 2 - 1) + 3 * d * B [ZMOD P] := by
  have he : p * (3 * d * M +
      (6 * p * j ^ 2 * r₀ + 4 * p ^ 2 * j ^ 3 + 3 * A * d ^ 3 * p ^ 2)) =
      p * (3 * l * R - j * (3 * r₀ ^ 2 - 1) + 3 * d * B) := by
    rw [hr] at hM
    unfold cubeNum at hn hM
    apply (mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide))
    linear_combination hn - hM
  have he' := mul_left_cancel₀ hp he
  rw [Int.modEq_iff_dvd]
  rcases hdiv with ⟨u, hu⟩
  refine ⟨6 * u * j ^ 2 * r₀ + 4 * P * u ^ 2 * j ^ 3 + 3 * A * d ^ 3 * P * u ^ 2, ?_⟩
  linear_combination -he' + (6 * j ^ 2 * r₀ + (4 * j ^ 3 + 3 * A * d ^ 3) * (p + P*u)) * hu

/-- Undo the factor `3*d` using an independently supplied modular inverse. -/
theorem quotient_mod_of_inverse (P d M rhs inv : ℤ)
    (h : 3*d*M ≡ rhs [ZMOD P]) (hi : inv*(3*d) ≡ 1 [ZMOD P]) :
    M ≡ inv*rhs [ZMOD P] := by
  have h₁ := Int.ModEq.mul (Int.ModEq.refl inv) h
  have h₂ := Int.ModEq.mul hi (Int.ModEq.refl M)
  rw [one_mul] at h₂
  rw [← mul_assoc] at h₁
  exact h₂.symm.trans h₁

/-- Exact separation of the cubic term and the positive lower-order correction. -/
theorem normalized_quotient (n r g A B M : ℚ) (hg : g ≠ 0)
    (hq : n = (r ^ 3 - r) / 6 + A * g ^ 3 - B * g + g * M) :
    M / g ^ 2 = n / g ^ 3 - A - (r / g) ^ 3 / 6 + (B + (r / g) / 6) / g ^ 2 := by
  rw [hq]
  field_simp
  ring

/-- One-thousandth slack is enough for all three rows at the verified scales. -/
theorem correction_bound (r g B : ℚ)
    (hg : 512 ≤ g) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 128*g) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 3) :
    0 ≤ (B + (r/g)/6) / g^2 ∧ (B + (r/g)/6) / g^2 < 1 / 1000 := by
  have hg' : 0 < g := by linarith
  have hrg : r/g ≤ 128 := (div_le_iff₀ hg').2 (by simpa [mul_comm] using hr₁)
  have hg2 : (512 : ℚ)^2 ≤ g^2 := pow_le_pow_left₀ (by norm_num) hg 2
  constructor
  · positivity
  · apply (div_lt_iff₀ (sq_pos_of_pos hg')).2
    linarith

/-- A grid cell with both endpoint inequalities bounds the true scaled norm. -/
theorem cell_bounds (n r g A B M vLo vHi wLo wHi lo hi : ℚ)
    (hg : 512 ≤ g) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 128*g)
    (hB₀ : 0 ≤ B) (hB₁ : B ≤ 3)
    (hq : n = (r ^ 3 - r) / 6 + A * g ^ 3 - B * g + g * M)
    (hv₀ : vLo ≤ n / g^3) (hv₁ : n / g^3 ≤ vHi)
    (hw₀ : 0 ≤ wLo) (hw₁ : wLo ≤ r/g) (hw₂ : r/g ≤ wHi)
    (hl : lo ≤ vLo - A - wHi^3/6)
    (hh : vHi - A - wLo^3/6 ≤ hi - 1/1000) :
    lo ≤ M/g^2 ∧ M/g^2 ≤ hi := by
  have hpos : 0 < g := by linarith
  rw [normalized_quotient n r g A B M hpos.ne' hq]
  obtain ⟨hlc, hhc⟩ := correction_bound r g B hg hr₀ hr₁ hB₀ hB₁
  have h₁ := pow_le_pow_left₀ hw₀ hw₁ 3
  have h₂ := pow_le_pow_left₀ (div_nonneg hr₀ hpos.le) hw₂ 3
  constructor <;> linarith

/-- If the stripped exponent is bounded by the certificate's exponent,
the certified lower bound survives removing powers of four. -/
theorem reduced_floor (h M m b e L : ℕ) (he : e ≤ b) (hM : M = 4^e * m)
    (hlower : 4^b * h^2 ≤ 2^L * M) : h^2 ≤ 2^L * m := by
  have hpow : 4^e ≤ (4:ℕ)^b := Nat.pow_le_pow_right (by decide) he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4:ℕ)^e by positivity)
  have hh := Nat.mul_le_mul_right (h^2) hpow
  rw [hM] at hlower
  calc
    4^e * h^2 ≤ 4^b * h^2 := hh
    _ ≤ 2^L * (4^e * m) := hlower
    _ = 4^e * (2^L * m) := by ring

/-- The arithmetic test on a fully stripped quotient excludes exactly the
Legendre obstruction for the original quotient. -/
theorem legendre_eligible_of_stripped (M m e : ℕ) (hm : M = 4^e * m)
    (h4 : m % 4 ≠ 0) (h8 : m % 8 ≠ 7) :
    ∀ a b : ℕ, M ≠ 4^a * (8*b+7) := by
  intro a b hab
  rcases Nat.le_total e a with hea | hae
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hea
    have eq : 4^e * m = 4^e * (4^j * (8*b+7)) := by
      rw [← hm, hab, pow_add, mul_assoc]
    have em := Nat.eq_of_mul_eq_mul_left (show 0 < (4:ℕ)^e by positivity) eq
    rcases j with _ | j
    · simp at em
      omega
    · rw [pow_succ', mul_assoc] at em
      omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hae
    have eq : 4^a * (4^j * m) = 4^a * (8*b+7) := by
      rw [← mul_assoc, ← pow_add, ← hm, hab]
    have em := Nat.eq_of_mul_eq_mul_left (show 0 < (4:ℕ)^a by positivity) eq
    rcases j with _ | j
    · simp at em
      omega
    · rw [pow_succ', mul_assoc] at em
      omega

/-- The precise lower endpoint of the analytic tail used in the paper audit. -/
def overlapStart : ℕ := 27 * 2^147

theorem overlap_below_published_endpoint :
    overlapStart ≤ 4962545917459763548345479408217967022324565755 := by
  decide +kernel

/-- The overlap starts in the upper part of band 50; every later band
has the weaker reduced-norm floor but a larger scale. -/
theorem band_overlap (n : ℕ) (hn : overlapStart ≤ n) :
    ∃ k : ℕ, (2^k)^3 ≤ n ∧ n < 8 * (2^k)^3 ∧
      (51 ≤ k ∨ (k = 50 ∧ 27 * (2^k)^3 ≤ 8*n)) := by
  let k := Nat.log 8 n
  have hp (i : ℕ) : (8:ℕ)^i = (2^i)^3 := by
    calc
      (8:ℕ)^i = (2^3)^i := by rfl
      _ = 2^(3*i) := (Nat.pow_mul 2 3 i).symm
      _ = 2^(i*3) := by rw [Nat.mul_comm]
      _ = (2^i)^3 := Nat.pow_mul 2 i 3
  have hinit : (8:ℕ)^50 ≤ overlapStart := by decide +kernel
  have hn0 : n ≠ 0 := by
    have hh : 0 < overlapStart := by decide +kernel
    omega
  have hlo : (8:ℕ)^k ≤ n := Nat.pow_log_le_self 8 hn0
  have hhi : n < (8:ℕ)^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hk : 50 ≤ k := by
    by_contra! h
    have hh : (8:ℕ)^(k+1) ≤ 8^50 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨k, by rwa [hp] at hlo, ?_, ?_⟩
  · rw [pow_succ, hp, mul_comm] at hhi
    exact hhi
  · rcases Nat.eq_or_lt_of_le hk with h | h
    · right
      have hh : 27 * (2^50)^3 = 8*overlapStart := by decide +kernel
      exact ⟨h.symm, by rw [← h, hh]; omega⟩
    · exact Or.inl (by omega)

theorem overlap_norm (k m : ℕ)
    (h : (51 ≤ k ∧ (2^k)^2 ≤ 32*m) ∨ (k=50 ∧ (2^k)^2 ≤ 2*m)) :
    2^97 ≤ m := by
  rcases h with ⟨hk, hm⟩ | ⟨hk, hm⟩
  · have hh : (2^51 : ℕ)^2 ≤ (2^k)^2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hk) _
    have e : (2^51 : ℕ)^2 = 32 * 2^97 := by decide +kernel
    rw [e] at hh
    omega
  · subst k
    have e : (2^50 : ℕ)^2 = 2 * 2^99 := by decide +kernel
    rw [e] at hm
    have ep : (2:ℕ)^97 ≤ 2^99 := by decide +kernel
    omega

/-- A lower endpoint that overlaps the finite SevenBridge certificate. -/
def kernelOverlapStart : ℕ := 27 * 2^84

theorem kernel_overlap_below_sevenBridge :
    kernelOverlapStart ≤ 600034713267865034226469569 := by
  decide +kernel

/-- The overlap starts in the upper part of band 29; every later band
has the weaker reduced-norm floor but a larger scale. -/
theorem kernel_band_overlap (n : ℕ) (hn : kernelOverlapStart ≤ n) :
    ∃ k : ℕ, (2^k)^3 ≤ n ∧ n < 8 * (2^k)^3 ∧
      (30 ≤ k ∨ (k = 29 ∧ 27 * (2^k)^3 ≤ 8*n)) := by
  let k := Nat.log 8 n
  have hp (i : ℕ) : (8:ℕ)^i = (2^i)^3 := by
    calc
      (8:ℕ)^i = (2^3)^i := by rfl
      _ = 2^(3*i) := (Nat.pow_mul 2 3 i).symm
      _ = 2^(i*3) := by rw [Nat.mul_comm]
      _ = (2^i)^3 := Nat.pow_mul 2 i 3
  have hinit : (8:ℕ)^29 ≤ kernelOverlapStart := by decide +kernel
  have hn0 : n ≠ 0 := by
    have hh : 0 < kernelOverlapStart := by decide +kernel
    omega
  have hlo : (8:ℕ)^k ≤ n := Nat.pow_log_le_self 8 hn0
  have hhi : n < (8:ℕ)^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hk : 29 ≤ k := by
    by_contra! h
    have hh : (8:ℕ)^(k+1) ≤ 8^29 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨k, by rwa [hp] at hlo, ?_, ?_⟩
  · rw [pow_succ, hp, mul_comm] at hhi
    exact hhi
  · rcases Nat.eq_or_lt_of_le hk with h | h
    · right
      have hh : 27 * (2^29)^3 = 8*kernelOverlapStart := by decide +kernel
      exact ⟨h.symm, by rw [← h, hh]; omega⟩
    · exact Or.inl (by omega)

theorem kernel_overlap_norm (k m : ℕ)
    (h : (30 ≤ k ∧ (2^k)^2 ≤ 32*m) ∨ (k=29 ∧ (2^k)^2 ≤ 2*m)) :
    2^55 ≤ m := by
  rcases h with ⟨hk, hm⟩ | ⟨hk, hm⟩
  · have hh : (2^30 : ℕ)^2 ≤ (2^k)^2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hk) _
    have e : (2^30 : ℕ)^2 = 32 * 2^55 := by decide +kernel
    rw [e] at hh
    omega
  · subst k
    have e : (2^29 : ℕ)^2 = 2 * 2^57 := by decide +kernel
    rw [e] at hm
    have ep : (2:ℕ)^55 ≤ 2^57 := by decide +kernel
    omega

#print axioms kernel_overlap_below_sevenBridge
#print axioms kernel_band_overlap
#print axioms kernel_overlap_norm

#print axioms quotient_scaled_mod
#print axioms cell_bounds
#print axioms band_overlap
#print axioms overlap_norm
#print axioms legendre_eligible_of_stripped

end Tetrahedral.NaturalBox
