import Proofs.Stagger
import Proofs.Watson
import Proofs.Uniform.SixBand
import Proofs.Unconditional

/-!
# The three-centre six-term certificate, and the selection implication

Centres `h−b, h, h+b`, signed offsets `u−d, y, u+d`:

  `r = 6Q(h) + h(2b² + 2u² + 2d² + y²) + 4bud`,      `Q(t) = (t³ − t)/6 = tet t`.

`six_of_witness`: if the three offsets fit inside their centres, `r` is a sum of at most six
tetrahedral numbers (indices `h−b ± (u−d)`, `h ± y`, `h+b ± (u+d)`).

`seven_of_good_selection`: if every `n > B` has some `k` with `tet k ≤ n` whose residual `n − tet k`
has a Watson divisor or a six-term witness, then every `n` is a sum of at most seven.
-/

namespace Tetrahedral

open Simplex

/-- Any list of at most `s` values `tet tᵢ` sums to a `SumOfAtMost 3 s` number. -/
lemma sumOfAtMost_tets (s : ℕ) (ts : List ℕ) (hlen : ts.length ≤ s) :
    SumOfAtMost 3 s (ts.map tet).sum := by
  refine ⟨(ts.map tet).filter (fun x => x != 0), ?_, ?_, ?_⟩
  · exact le_trans (List.length_filter_le _ _) (by simpa using hlen)
  · intro x hx
    simp only [List.mem_filter, List.mem_map, bne_iff_ne, ne_eq] at hx
    obtain ⟨⟨t, _, rfl⟩, hne⟩ := hx
    refine ⟨t + 1, ?_, rfl⟩
    by_contra hc
    apply hne
    have : t < 2 := by omega
    interval_cases t <;> decide
  · exact List.sum_filter_bne_zero _

/-- **Six-term certificate.** -/
theorem six_of_witness (r h b d y : ℕ) (u : ℤ) (hb : b ≤ h) (hy : y ≤ h)
    (h1 : (u - d).natAbs ≤ h - b) (h3 : (u + d).natAbs ≤ h + b)
    (hr : (r : ℤ) = 6 * tet h + h * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d) :
    SumOfAtMost 3 6 r := by
  have p1 := pair_choose (h - b) (u - d).natAbs h1
  have p2 := pair_choose h y hy
  have p3 := pair_choose (h + b) (u + d).natAbs h3
  have p0 := pair_choose h b hb
  have hx1 : (((u - d).natAbs : ℕ) : ℤ) ^ 2 = (u - d) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have hx3 : (((u + d).natAbs : ℕ) : ℤ) ^ 2 = (u + d) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  have hbh : ((h - b : ℕ) : ℤ) = h - b := by push_cast [Nat.cast_sub hb]; ring
  have z1 : ((((h - b) + (u - d).natAbs + 1).choose 3 + ((h - b) - (u - d).natAbs + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h - b + 1).choose 3 : ℕ) : ℤ) + (h - b) * (u - d) ^ 2 := by
    rw [p1]; push_cast; rw [hbh, sq_abs]
  have z2 : (((h + y + 1).choose 3 + (h - y + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h + 1).choose 3 : ℕ) : ℤ) + h * y ^ 2 := by rw [p2]; push_cast; ring
  have z3 : ((((h + b) + (u + d).natAbs + 1).choose 3 + ((h + b) - (u + d).natAbs + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h + b + 1).choose 3 : ℕ) : ℤ) + (h + b) * (u + d) ^ 2 := by
    rw [p3]; push_cast; rw [sq_abs]
  have z0 : (((h + b + 1).choose 3 + (h - b + 1).choose 3 : ℕ) : ℤ)
      = 2 * (((h + 1).choose 3 : ℕ) : ℤ) + h * b ^ 2 := by rw [p0]; push_cast; ring
  have key : (r : ℤ) = ((((h - b) + (u - d).natAbs + 1).choose 3 + ((h - b) - (u - d).natAbs + 1).choose 3
      + ((h + y + 1).choose 3 + (h - y + 1).choose 3)
      + (((h + b) + (u + d).natAbs + 1).choose 3 + ((h + b) - (u + d).natAbs + 1).choose 3) : ℕ) : ℤ) := by
    push_cast at z0 z1 z2 z3 ⊢
    simp only [tet] at hr
    push_cast at hr
    linear_combination hr - z1 - z2 - z3 - 2 * z0
  have hsum : r = List.sum (List.map tet [h - b + (u - d).natAbs, h - b - (u - d).natAbs, h + y, h - y,
      h + b + (u + d).natAbs, h + b - (u + d).natAbs]) := by
    have : r = ((h - b) + (u - d).natAbs + 1).choose 3 + ((h - b) - (u - d).natAbs + 1).choose 3
      + ((h + y + 1).choose 3 + (h - y + 1).choose 3)
      + (((h + b) + (u + d).natAbs + 1).choose 3 + ((h + b) - (u + d).natAbs + 1).choose 3) := by
      exact_mod_cast key
    rw [this]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tet]; ring
  rw [hsum]
  exact sumOfAtMost_tets 6 _ (by simp)

/-- A residual is *good* if it has a Watson divisor or a six-term witness. -/
def GoodResidual (r : ℕ) : Prop :=
  (∃ M : ℕ, M % 2 = 1 ∧ M ∣ r ∧ M ^ 3 < 8 * r ∧ 4 * r < M ^ 3) ∨
  (∃ h b d y : ℕ, ∃ u : ℤ, b ≤ h ∧ y ≤ h ∧ (u - d).natAbs ≤ h - b ∧ (u + d).natAbs ≤ h + b ∧
    (r : ℤ) = 6 * tet h + h * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d)

lemma six_of_good (r : ℕ) (hg : GoodResidual r) : SumOfAtMost 3 6 r := by
  rcases hg with ⟨M, hM, hdiv, h1, h2⟩ | ⟨h, b, d, y, u, hb, hy, h1, h3, hr⟩
  · exact watson_six M r hM hdiv h1 h2
  · exact six_of_witness r h b d y u hb hy h1 h3 hr

/-- **Selection implication.** One good residual per large target suffices. -/
theorem seven_of_good_selection
    (hsel : ∀ n : ℕ, 600034713267865034226469569 < n → ∃ k, tet k ≤ n ∧ GoodResidual (n - tet k)) :
    ∀ n : ℕ, SumOfAtMost 3 7 n := by
  intro n
  by_cases hB : n ≤ 600034713267865034226469569
  · exact seven_upto_B n hB
  push_neg at hB
  obtain ⟨k, hk, hg⟩ := hsel n hB
  have := seven_of_six_add (n - tet k) k (six_of_good _ hg)
  rwa [show tet k + (n - tet k) = n by omega] at this

/-- Regression at `a = 10`: `r = 1003948605524`, `h = 8192`, `b = 121`, `d = 171`, `u = 631`,
`y = 7386` (indices 8531, 7611, 15578, 806, 9115, 7511). -/
theorem six_regression : SumOfAtMost 3 6 1003948605524 :=
  six_of_witness 1003948605524 8192 121 171 7386 631 (by norm_num) (by norm_num) (by decide)
    (by decide) (by simp only [tet]; norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial])

/-- **Size bounds for the centred construction.** `h = 8H`, `935H³ ≤ r ≤ (1873/2)H³`,
`0 < b, d` with `2b, 2d ≤ H` (i.e. `b, d ≤ h/16`), `|u| ≤ H` (= `h/8`), and `hY` the defining
equation of `Y`. Then `3h² < 4Y < (7/2)h²`, i.e. `3h²/4 < Y < 7h²/8`. -/
theorem centred_Y_bounds (H r b d : ℤ) (u Y : ℤ) (hH : 1 ≤ H)
    (hr1 : 935 * H ^ 3 ≤ r) (hr2 : 2 * r ≤ 1873 * H ^ 3)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hb : 2 * b ≤ H) (hd : 2 * d ≤ H) (hu : |u| ≤ H)
    (hY : (8 * H) * Y = r - ((8 * H) ^ 3 - 8 * H) - 4 * b * u * d - 2 * (8 * H) * (b ^ 2 + u ^ 2 + d ^ 2)) :
    3 * (8 * H) ^ 2 < 4 * Y ∧ 8 * Y < 7 * (8 * H) ^ 2 := by
  have hu' := abs_le.mp hu
  have hbd2 : 4 * (b * d) ≤ H ^ 2 := by nlinarith [mul_le_mul hb hd (by linarith) (by linarith)]
  have hbud : |4 * b * u * d| ≤ H ^ 3 := by
    rw [show 4 * b * u * d = (4 * (b * d)) * u by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc 4 * (b * d) * |u| ≤ H ^ 2 * H := mul_le_mul hbd2 hu (abs_nonneg _) (by positivity)
      _ = H ^ 3 := by ring
  have hu2 : u ^ 2 ≤ H ^ 2 := by
    have := abs_le_abs hu (by linarith [abs_nonneg u]) 
    nlinarith [sq_abs u, abs_nonneg u, mul_le_mul hu hu (abs_nonneg u) (by linarith)]
  have hsq : 4 * (b ^ 2 + u ^ 2 + d ^ 2) ≤ 6 * H ^ 2 := by
    nlinarith [mul_le_mul hb hb (by linarith) (by linarith), mul_le_mul hd hd (by linarith) (by linarith)]
  have hb3 := abs_le.mp hbud
  have hH0 : (0 : ℤ) < H := by linarith
  constructor
  · -- 4·(8H)·Y ≥ 1592 H³ + 32 H > 1536 H³ = 3 (8H)³
    have : 3 * (8 * H) ^ 2 * (8 * H) < 4 * Y * (8 * H) := by nlinarith
    nlinarith
  · have : 8 * Y * (8 * H) < 7 * (8 * H) ^ 2 * (8 * H) := by nlinarith
    nlinarith

/-- **Existence of the centred `u`.** For odd `b, d` and `4 ∣ r`, some `u` with `|u| ≤ H`
satisfies `8H ∣ r − 4bud`. -/
theorem centred_u_exists (a : ℕ) (r b d : ℤ) (hb : b % 2 = 1) (hd : d % 2 = 1) (h4 : 4 ∣ r) :
    ∃ u : ℤ, |u| ≤ 2 ^ a ∧ (8 * 2 ^ a : ℤ) ∣ r - 4 * b * u * d := by
  set M : ℤ := 2 * 2 ^ a with hM
  have hMpos : 0 < M := by positivity
  -- b·d is a unit modulo M
  have hcop : IsCoprime (b * d) M := by
    have h2 : IsCoprime (b * d) 2 := by
      obtain ⟨t, ht⟩ : ∃ t, b * d = 2 * t + 1 := ⟨(b * d - 1) / 2, by
        have : (b * d) % 2 = 1 := by rw [Int.mul_emod, hb, hd]; rfl
        omega⟩
      rw [ht]; exact ⟨1, -t, by ring⟩
    rw [hM]; exact h2.mul_right (h2.pow_right)
  obtain ⟨s, t, hst⟩ := hcop
  obtain ⟨r4, hr4⟩ := h4
  -- u0 ≡ r4·s (mod M), then centre it in [-M/2, M/2]
  set u0 := (r4 * s) % M
  have hu0 : 0 ≤ u0 ∧ u0 < M := ⟨Int.emod_nonneg _ hMpos.ne', Int.emod_lt_of_pos _ hMpos⟩
  have hcong : M ∣ r4 - b * d * u0 := by
    have e1 : M ∣ r4 * s - u0 := by
      have := Int.mul_ediv_add_emod (r4 * s) M
      exact ⟨(r4 * s) / M, by linarith⟩
    have e2 : r4 - b * d * u0 = r4 * (s * (b * d) + t * M) - b * d * u0 := by rw [hst]; ring
    rw [e2]
    have : r4 * (s * (b * d) + t * M) - b * d * u0 = b * d * (r4 * s - u0) + M * (r4 * t) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right e1 _) (dvd_mul_right _ _)
  have hMa : M = 2 * 2 ^ a := rfl
  by_cases hc : u0 ≤ 2 ^ a
  · refine ⟨u0, by rw [abs_of_nonneg hu0.1]; exact hc, ?_⟩
    obtain ⟨c, hc'⟩ := hcong
    exact ⟨c, by rw [hr4]; linear_combination 4 * hc' - 0 * hMa⟩
  · refine ⟨u0 - M, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [hu0.2]
    · obtain ⟨c, hc'⟩ := hcong
      exact ⟨c + b * d, by rw [hr4, hMa] at *; linear_combination 4 * hc'⟩

/-- Core: from `M = A² + B² + C²` with `B ≡ C (mod 2)` and `M ≤ h²`, a six-term certificate
with centres `h−b, h, h+b`, offsets `u, y, u` (`d = 0`). -/
lemma six_of_divisor_core (r h M : ℕ) (A B C : ℤ) (hM : A ^ 2 + B ^ 2 + C ^ 2 = (M : ℤ))
    (hBC : (2 : ℤ) ∣ B - C) (hMh : M ≤ h ^ 2) (hr : (r : ℤ) = 6 * tet h + h * M) :
    SumOfAtMost 3 6 r := by
  obtain ⟨t, ht⟩ := hBC
  set u : ℤ := C + t with hu
  set b' : ℤ := t with hb'
  have hBv : B = C + 2 * t := by linarith
  have hid : (M : ℤ) = A ^ 2 + 2 * u ^ 2 + 2 * b' ^ 2 := by rw [← hM, hBv, hu, hb']; ring
  have hMz : (M : ℤ) ≤ (h : ℤ) ^ 2 := by exact_mod_cast hMh
  have qA := sq_nonneg A
  have qu := sq_nonneg u
  have qb := sq_nonneg b'
  -- |A| ≤ h
  have hy : A.natAbs ≤ h := natAbs_le_of_sq A h (by nlinarith)
  -- |u| + |b'| ≤ h
  have hsum : (|u| + |b'|) ^ 2 ≤ (h : ℤ) ^ 2 := by
    have h1 : (|u| + |b'|) ^ 2 ≤ 2 * (u ^ 2 + b' ^ 2) := by
      nlinarith [sq_abs u, sq_abs b', sq_nonneg (|u| - |b'|)]
    nlinarith
  have hsum' : |u| + |b'| ≤ (h : ℤ) := by
    by_contra hc
    push_neg at hc
    have h0 : (0 : ℤ) ≤ h := by positivity
    nlinarith [abs_nonneg u, abs_nonneg b']
  set b := b'.natAbs
  have hbz : (b : ℤ) = |b'| := Int.natCast_natAbs b'
  have hbh : b ≤ h := by have := abs_nonneg u; omega
  refine six_of_witness r h b 0 A.natAbs u hbh hy ?_ ?_ ?_
  · -- |u - 0| ≤ h - b
    have : (u - ((0 : ℕ) : ℤ)).natAbs = u.natAbs := by simp
    rw [this]
    have h2 : (u.natAbs : ℤ) ≤ (h : ℤ) - b := by rw [Int.natCast_natAbs]; linarith
    omega
  · have : (u + ((0 : ℕ) : ℤ)).natAbs = u.natAbs := by simp
    rw [this]
    have h2 : (u.natAbs : ℤ) ≤ (h : ℤ) + b := by rw [Int.natCast_natAbs]; linarith [abs_nonneg b']
    omega
  · have hA : ((A.natAbs : ℕ) : ℤ) ^ 2 = A ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    have hb2 : ((b : ℕ) : ℤ) ^ 2 = b' ^ 2 := by rw [hbz, sq_abs]
    push_cast
    rw [sq_abs, hb2]
    linear_combination hr + (h : ℤ) * hid

/-- **Forced six-term witness on the divisor subclass.** If `h ∣ r` and
`M = r/h − h² + 1` satisfies `0 ≤ M ≤ h²` and `M ≠ 4^e(8l+7)`, then `r` is a sum of at most six
tetrahedral numbers. (Stated with `r = 6·tet h + h·M`, i.e. `r = h³ − h + hM`.) -/
theorem six_of_divisor (r h M : ℕ) (hMh : M ≤ h ^ 2) (hM : NotExc M)
    (hr : r = 6 * tet h + h * M) : SumOfAtMost 3 6 r := by
  obtain ⟨A, B, C, hABC⟩ := three_sq_int M hM
  have hrz : (r : ℤ) = 6 * tet h + h * M := by exact_mod_cast hr
  rcases par_any (A : ZMod 2) B C with h1 | h1 | h1
  · -- A ≡ B: use (C, A, B)
    exact six_of_divisor_core r h M C A B (by rw [← hABC]; ring) (two_dvd_sub_of_z2 _ _ h1) hMh hrz
  · exact six_of_divisor_core r h M B A C (by rw [← hABC]; ring) (two_dvd_sub_of_z2 _ _ h1) hMh hrz
  · exact six_of_divisor_core r h M A B C hABC (two_dvd_sub_of_z2 _ _ h1) hMh hrz

end Tetrahedral

#print axioms Tetrahedral.six_of_witness
#print axioms Tetrahedral.seven_of_good_selection
#print axioms Tetrahedral.six_regression
#print axioms Tetrahedral.centred_Y_bounds
#print axioms Tetrahedral.centred_u_exists
#print axioms Tetrahedral.six_of_divisor
