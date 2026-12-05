import Proofs.Uniform.SixBand

/-!
# Reduction to six-term representations at five {2,3}-smooth scales per dyadic period

For `x : ℕ`, `tet (6x) = 36x³ − x`, so `tet (6x) − tet (6y) = (x − y)(36(x² + xy + y²) − 1)`.
The second factor is prime to 2 and 3, so `t ↦ tet (6t) mod D` is a bijection of `ℤ/D` whenever
`D = 2^i 3^j`. For such `D` and every `n` choose `t < D` with `tet (6t) ≡ n (mod D)`;
then `0 ≤ tet (6t) < 36 D³` and `r = n − tet (6t)` is a multiple of `D`.
If `447 D³ ≤ 2n ≤ 750 D³` then `375 D³ ≤ 2r` and `r ≤ 375 D³`.

Scales: `D = c · 2^a` with `c ∈ {64, 72, 81, 96, 108}` (i.e. `H, 9H/8, 81H/64, 3H/2, 27H/16` for
`H = 2^(a+6)`), consecutive ratios at most `32/27`; `(447/2)(32/27)³ < 375` makes the intervals
`[447D³/2, 375D³]` overlap, and the first one (`a = 21`, `D = 2^27`) starts at
`447 · 2^80 = 540389841367739241093660672 ≤ B`, the bound of `seven_upto_B`.
-/

namespace Tetrahedral

open Simplex

lemma tet_six_mul (x : ℕ) : (tet (6 * x) : ℤ) = 36 * (x : ℤ) ^ 3 - x := by
  have h := six_mul_tet_int (6 * x)
  push_cast at h
  linarith

lemma tet_six_sub (x y : ℕ) :
    (tet (6 * x) : ℤ) - tet (6 * y) = ((x : ℤ) - y) * (36 * ((x : ℤ) ^ 2 + x * y + (y : ℤ) ^ 2) - 1) := by
  rw [tet_six_mul, tet_six_mul]; ring

lemma isCoprime_smooth (i j : ℕ) (q : ℤ) : IsCoprime ((2 : ℤ) ^ i * 3 ^ j) (36 * q - 1) := by
  apply IsCoprime.symm
  apply IsCoprime.mul_right
  · apply IsCoprime.pow_right
    exact ⟨-1, 18 * q, by ring⟩
  · apply IsCoprime.pow_right
    exact ⟨-1, 12 * q, by ring⟩

/-- `t ↦ tet (6t) mod D` hits every residue when `D = 2^i 3^j`. -/
theorem exists_tet_six_mod_of (D n : ℕ) (hD : 0 < D) (hcop0 : ∀ q : ℤ, IsCoprime (D : ℤ) (36 * q - 1)) :
    ∃ t, t < D ∧ tet (6 * t) % D = n % D := by
  let f : Fin D → Fin D := fun t => ⟨tet (6 * t.val) % D, Nat.mod_lt _ hD⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Fin.mk.injEq] at hxy
    have hm : Nat.ModEq D (tet (6 * x.val)) (tet (6 * y.val)) := hxy
    have hdvd := (Nat.modEq_iff_dvd.mp hm)
    rw [tet_six_sub] at hdvd
    have hcop := hcop0 ((y.val : ℤ) ^ 2 + y.val * x.val + (x.val : ℤ) ^ 2)
    have h2 := hcop.dvd_of_dvd_mul_right hdvd
    have hx := x.isLt; have hy := y.isLt
    have h0 : (y.val : ℤ) - x.val = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [abs_lt]; constructor <;> omega
    exact Fin.ext (by omega)
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj ⟨n % D, Nat.mod_lt _ hD⟩
  refine ⟨t.val, t.isLt, ?_⟩
  simpa [f] using congrArg Fin.val ht

theorem exists_tet_six_mod (i j n : ℕ) :
    ∃ t, t < 2 ^ i * 3 ^ j ∧ tet (6 * t) % (2 ^ i * 3 ^ j) = n % (2 ^ i * 3 ^ j) :=
  exists_tet_six_mod_of _ n (by positivity) (fun q => by push_cast; exact isCoprime_smooth i j q)

lemma tet_six_lt (t D : ℕ) (ht : t < D) : tet (6 * t) < 36 * D ^ 3 := by
  have h := tet_six_mul t
  have h3 : t ^ 3 < D ^ 3 := Nat.pow_lt_pow_left ht (by norm_num)
  have h3' : ((t : ℤ)) ^ 3 < (D : ℤ) ^ 3 := by exact_mod_cast h3
  have : (tet (6 * t) : ℤ) < 36 * (D : ℤ) ^ 3 := by
    have : (0 : ℤ) ≤ t := by positivity
    linarith
  exact_mod_cast this

/-- The six-term band at scale `D`: every multiple `r` of `D` with `375D³/2 ≤ r ≤ 375D³`
is a sum of at most six tetrahedral numbers. -/
def SixScale (D : ℕ) : Prop :=
  ∀ r : ℕ, D ∣ r → 375 * D ^ 3 ≤ 2 * r → r ≤ 375 * D ^ 3 → SumOfAtMost 3 6 r

/-- **One scale.** For `D` whose residues `tet (6t) mod D` are onto (e.g. `D = 2^i 3^j`), the band
at scale `D` gives seven terms on `[447D³/2, 375D³]`. -/
theorem seven_of_scale_of (D n : ℕ) (hD : 0 < D) (hcop : ∀ q : ℤ, IsCoprime (D : ℤ) (36 * q - 1))
    (hsix : SixScale D) (h1 : 447 * D ^ 3 ≤ 2 * n) (h2 : n ≤ 375 * D ^ 3) : SumOfAtMost 3 7 n := by
  obtain ⟨t, htD, hmod⟩ := exists_tet_six_mod_of D n hD hcop
  have hlt := tet_six_lt t D htD
  generalize hP : D ^ 3 = P at hlt h1 h2 hsix
  have hdvd : D ∣ n - tet (6 * t) := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm |> Nat.dvd_of_mod_eq_zero
  have h6 := hsix (n - tet (6 * t)) hdvd (by omega) (by omega)
  have := seven_of_six_add _ (6 * t) h6
  rwa [show tet (6 * t) + (n - tet (6 * t)) = n by omega] at this

theorem seven_of_scale (i j n : ℕ) (hsix : SixScale (2 ^ i * 3 ^ j))
    (h1 : 447 * (2 ^ i * 3 ^ j) ^ 3 ≤ 2 * n) (h2 : n ≤ 375 * (2 ^ i * 3 ^ j) ^ 3) :
    SumOfAtMost 3 7 n :=
  seven_of_scale_of _ n (by positivity) (fun q => by push_cast; exact isCoprime_smooth i j q) hsix h1 h2

/-- The hypothesis: the band holds at the five scales `c · 2^a`, `c ∈ {64,72,81,96,108}`, `a ≥ 21`. -/
def SixScales : Prop :=
  ∀ a : ℕ, 21 ≤ a → SixScale (64 * 2 ^ a) ∧ SixScale (72 * 2 ^ a) ∧ SixScale (81 * 2 ^ a) ∧
    SixScale (96 * 2 ^ a) ∧ SixScale (108 * 2 ^ a)

lemma cube_c_pow (c a : ℕ) : (c * 2 ^ a) ^ 3 = c ^ 3 * 8 ^ a := by
  rw [mul_pow, ← pow_mul, mul_comm a 3, pow_mul]; norm_num

/-- **Reduction theorem.** -/
theorem seven_of_sixScales (h : SixScales) : ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hB : n ≤ 600034713267865034226469569
  · exact seven_upto_B n hB
  push_neg at hB
  classical
  have hex : ∃ a, 2 * n < 447 * 2097152 * 8 ^ a := by
    refine ⟨n, ?_⟩
    have : n < 8 ^ n := by
      calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
    omega
  set a := Nat.find hex with ha
  have hhi : 2 * n < 447 * 2097152 * 8 ^ a := Nat.find_spec hex
  have ha21 : 21 ≤ a := by
    by_contra hc
    push_neg at hc
    have : 8 ^ a ≤ 8 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlo : 447 * 262144 * 8 ^ a ≤ 2 * n := by
    have hmin := Nat.find_min hex (show a - 1 < a by omega)
    push_neg at hmin
    have e : 8 ^ a = 8 * 8 ^ (a - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  obtain ⟨s64, s72, s81, s96, s108⟩ := h a ha21
  have c64 : 64 * 2 ^ a = 2 ^ (a + 6) * 3 ^ 0 := by rw [pow_add]; ring
  have c72 : 72 * 2 ^ a = 2 ^ (a + 3) * 3 ^ 2 := by rw [pow_add]; ring
  have c81 : 81 * 2 ^ a = 2 ^ a * 3 ^ 4 := by ring
  have c96 : 96 * 2 ^ a = 2 ^ (a + 5) * 3 ^ 1 := by rw [pow_add]; ring
  have c108 : 108 * 2 ^ a = 2 ^ (a + 2) * 3 ^ 3 := by rw [pow_add]; ring
  have k64 := cube_c_pow 64 a; have k72 := cube_c_pow 72 a; have k81 := cube_c_pow 81 a
  have k96 := cube_c_pow 96 a; have k108 := cube_c_pow 108 a
  norm_num at k64 k72 k81 k96 k108
  generalize hg : 8 ^ a = g at hhi hlo k64 k72 k81 k96 k108
  by_cases q1 : 2 * n < 447 * 373248 * g
  · rw [c64] at s64 k64
    exact seven_of_scale _ _ n s64 (by rw [k64]; omega) (by rw [k64]; omega)
  by_cases q2 : 2 * n < 447 * 531441 * g
  · rw [c72] at s72 k72
    exact seven_of_scale _ _ n s72 (by rw [k72]; omega) (by rw [k72]; omega)
  by_cases q3 : 2 * n < 447 * 884736 * g
  · rw [c81] at s81 k81
    exact seven_of_scale _ _ n s81 (by rw [k81]; omega) (by rw [k81]; omega)
  by_cases q4 : 2 * n < 447 * 1259712 * g
  · rw [c96] at s96 k96
    exact seven_of_scale _ _ n s96 (by rw [k96]; omega) (by rw [k96]; omega)
  · rw [c108] at s108 k108
    exact seven_of_scale _ _ n s108 (by rw [k108]; omega) (by rw [k108]; omega)

end Tetrahedral
