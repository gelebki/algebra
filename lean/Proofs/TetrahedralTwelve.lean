import Proofs.Tetrahedral

/-!
# Every natural number is a sum of at most 12 tetrahedral numbers — the large-n part

Two pairing centres `x` and `y = x + d` (coprime), each carrying three pairs whose squares
come from the three-square theorem we proved for numbers `≡ 3 (mod 8)`:

  n = (x³ − x + x·A) + (y³ − y + y·B),   A ≡ B ≡ 3 (mod 8).

Writing `A = 3 + 8a`, `B = 3 + 8b` this is `n = base x d + 8·(x·a + y·b)`. Coprimality lets us
solve `x·a + y·b = M` for every `M` in a window. The remainder of `n` mod 8 decides the choice
of `d ∈ {1, 2, 4}` and of `x mod 8` (table `okClass`).
-/

namespace Tetrahedral

open Simplex

/-- `base x d = (x³ − x) + (y³ − y) + 3x + 3y` with `y = x + d`. -/
def base (x d : ℕ) : ℕ := (x ^ 3 - x) + ((x + d) ^ 3 - (x + d)) + 3 * x + 3 * (x + d)

/-- **Window lemma.** For coprime centres `x ≥ 7` and `x + d` (`1 ≤ d`), every
`base x d + 8·M` with `(x+d)(x−1) ≤ M ≤ x·⌊(x²−3)/8⌋` is a sum of at most 12 tetrahedral numbers. -/
theorem twelve_window (x d M : ℕ) (hx : 7 ≤ x) (hd : 1 ≤ d) (hcop : Nat.Coprime x (x + d))
    (hlo : (x + d) * (x - 1) ≤ M) (hhi : M ≤ x * ((x ^ 2 - 3) / 8)) :
    SumOfAtMost 3 12 (base x d + 8 * M) := by
  set y := x + d with hy
  have hx0 : 0 < x := by omega
  have : NeZero x := ⟨by omega⟩
  -- b < x with x ∣ M − y·b
  obtain ⟨b, hb, hdiv⟩ : ∃ b < x, (x : ℤ) ∣ (M : ℤ) - y * b := by
    let u := ZMod.unitOfCoprime y hcop.symm
    let w : ZMod x := (M : ZMod x) * ((u⁻¹ : (ZMod x)ˣ) : ZMod x)
    refine ⟨w.val, ZMod.val_lt w, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, show ((y : ℕ) : ZMod x) = (u : ZMod x) from
      (ZMod.coe_unitOfCoprime y _).symm]
    simp only [w]
    rw [mul_left_comm, Units.mul_inv, mul_one, sub_self]
  have hyb : y * b ≤ M := le_trans (Nat.mul_le_mul_left y (by omega)) hlo
  obtain ⟨a, ha⟩ : x ∣ M - y * b := by
    have : ((M - y * b : ℕ) : ℤ) = (M : ℤ) - y * b := by push_cast [Nat.cast_sub hyb]; ring
    exact Int.natCast_dvd_natCast.mp (this ▸ hdiv)
  -- bounds on A = 3 + 8a and B = 3 + 8b
  have hxa : x * a ≤ x * ((x ^ 2 - 3) / 8) := by
    calc x * a = M - y * b := ha.symm
      _ ≤ M := Nat.sub_le _ _
      _ ≤ _ := hhi
  have ha' : a ≤ (x ^ 2 - 3) / 8 := Nat.le_of_mul_le_mul_left hxa hx0
  have hx2 : 49 ≤ x ^ 2 := by nlinarith
  have hA : 3 + 8 * a ≤ x ^ 2 := by
    have := Nat.mul_div_le (x ^ 2 - 3) 8
    omega
  have hB : 3 + 8 * b ≤ y ^ 2 := by
    have : x + 1 ≤ y := by omega
    nlinarith
  have h1 := six_pairs x (3 + 8 * a) (by omega) hA
  have h2 := six_pairs y (3 + 8 * b) (by omega) hB
  have h12 := SumOfAtMost.add' h1 h2
  have e : x ^ 3 - x + x * (3 + 8 * a) + (y ^ 3 - y + y * (3 + 8 * b)) = base x d + 8 * M := by
    have e1 : x * (3 + 8 * a) = 3 * x + 8 * (x * a) := by ring
    have e2 : y * (3 + 8 * b) = 3 * y + 8 * (y * b) := by ring
    rw [e1, e2]
    simp only [base, ← hy]
    omega
  rw [← e]
  simpa using h12

/-- Choice of the second centre's offset `d` from `n mod 8`. -/
def dOf : ℕ → ℕ
  | 0 => 2 | 1 => 1 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 4 | _ => 1

/-- Allowed residues `x mod 8` for each `n mod 8`. -/
def okClass (r s : ℕ) : Bool :=
  match r with
  | 0 => s == 3 || s == 7 | 1 => s == 3 || s == 6 | 2 => s == 1 || s == 5
  | 3 => s == 0 || s == 5 | 4 => s == 1 || s == 5 | 5 => s == 2 || s == 7
  | 6 => s == 3 || s == 7 | _ => s == 1 || s == 4

lemma table_mod8 : ∀ r < 8, ∀ s < 8, okClass r s = true →
    ((s : ZMod 8) ^ 3 - s + ((s : ZMod 8) + (dOf r : ZMod 8)) ^ 3 - ((s : ZMod 8) + (dOf r : ZMod 8))
      + 3 * s + 3 * ((s : ZMod 8) + (dOf r : ZMod 8))) = (r : ZMod 8) := by
  decide

lemma table_gap : ∀ r < 8, ∀ s < 8, ∃ g < 6, 1 ≤ g ∧ okClass r ((s + g) % 8) = true := by
  decide

lemma table_coprime : ∀ r < 8, ∀ s < 8, okClass r s = true →
    Nat.gcd (s % dOf r) (dOf r) = 1 := by
  decide

lemma table_d : ∀ r < 8, 1 ≤ dOf r ∧ dOf r ≤ 4 ∧ dOf r ∣ 8 := by decide

lemma base_cast (x d : ℕ) : ((base x d : ℕ) : ZMod 8) =
    (x : ZMod 8) ^ 3 - x + ((x : ZMod 8) + d) ^ 3 - ((x : ZMod 8) + d) + 3 * x
      + 3 * ((x : ZMod 8) + d) := by
  have h1 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
  have h2 : x + d ≤ (x + d) ^ 3 := Nat.le_self_pow (by norm_num) (x + d)
  unfold base
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

lemma base_mod (x r : ℕ) (hr : r < 8) (hok : okClass r (x % 8) = true) :
    base x (dOf r) % 8 = r := by
  have h := table_mod8 r hr (x % 8) (Nat.mod_lt _ (by norm_num)) hok
  rw [ZMod.natCast_mod] at h
  have : ((base x (dOf r) : ℕ) : ZMod 8) = ((r : ℕ) : ZMod 8) := by rw [base_cast, h]
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rw [this, Nat.mod_eq_of_lt hr]

lemma coprime_of_ok (x r : ℕ) (hr : r < 8) (hok : okClass r (x % 8) = true) :
    Nat.Coprime x (x + dOf r) := by
  obtain ⟨-, -, hd8⟩ := table_d r hr
  rw [Nat.coprime_self_add_right, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,
    ← Nat.mod_mod_of_dvd x hd8]
  exact table_coprime r hr (x % 8) (Nat.mod_lt _ (by norm_num)) hok

/-- Lower and upper ends of the window for centre `x` and offset `d`. -/
def lo (x d : ℕ) : ℕ := base x d + 8 * ((x + d) * (x - 1))
def hi (x d : ℕ) : ℕ := base x d + 8 * (x * ((x ^ 2 - 3) / 8))

/-- The windows overlap: `lo (x+g) d ≤ hi x d + 8` for `x ≥ 49`, `g ≤ 5`, `1 ≤ d ≤ 4`. -/
lemma overlap12 (x d g : ℕ) (hx : 49 ≤ x) (hd1 : 1 ≤ d) (hd : d ≤ 4) (hg : g ≤ 5) :
    lo (x + g) d ≤ hi x d + 8 := by
  obtain ⟨q, hqd⟩ : ∃ q, q = (x ^ 2 - 3) / 8 := ⟨_, rfl⟩
  have hq : x ^ 2 ≤ 8 * q + 10 := by
    have := Nat.lt_mul_div_succ (x ^ 2 - 3) (show 0 < 8 by norm_num)
    rw [← hqd] at this
    omega
  have hx3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
  have hb1 : x + g ≤ (x + g) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hb2 : x + d ≤ (x + d) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hb3 : x + g + d ≤ (x + g + d) ^ 3 := Nat.le_self_pow (by norm_num) _
  have key : ((lo (x + g) d : ℕ) : ℤ) ≤ ((hi x d + 8 : ℕ) : ℤ) := by
    simp only [lo, hi, base, ← hqd]
    push_cast [Nat.cast_sub hx3, Nat.cast_sub hb1, Nat.cast_sub hb2, Nat.cast_sub hb3,
      Nat.cast_sub (show 1 ≤ x + g by omega), Nat.cast_sub (show 1 ≤ x by omega)]
    have hq' : (x : ℤ) ^ 2 ≤ 8 * q + 10 := by exact_mod_cast hq
    have hX : (49 : ℤ) ≤ x := by exact_mod_cast hx
    have hxq : (x : ℤ) * x ^ 2 ≤ x * (8 * q + 10) := mul_le_mul_of_nonneg_left hq' (by positivity)
    have hg' : g ≤ 5 := hg
    have hd' : 1 ≤ d ∧ d ≤ 4 := ⟨hd1, hd⟩
    interval_cases g <;> interval_cases d <;> push_cast <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hX),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hX)) (sub_nonneg.mpr hX)]
  exact_mod_cast key

lemma start_exists : ∀ r < 8, ∃ x0 < 57, 49 ≤ x0 ∧ okClass r (x0 % 8) = true ∧
    lo x0 (dOf r) ≤ 329019 := by
  decide

/-- **Large n.** Every `n ≥ 329019` is a sum of at most 12 tetrahedral numbers. -/
theorem twelve_large (n : ℕ) (hn : 329019 ≤ n) : SumOfAtMost 3 12 n := by
  classical
  set r := n % 8 with hr
  have hr8 : r < 8 := Nat.mod_lt _ (by norm_num)
  set d := dOf r with hdd
  obtain ⟨hd1, hd4, -⟩ := table_d r hr8
  set P : ℕ → Prop := fun x => okClass r (x % 8) = true ∧ 49 ≤ x ∧ lo x d ≤ n with hP
  obtain ⟨x0, hx057, hx0a, hx0b, hx0c⟩ := start_exists r hr8
  rw [← hdd] at hx0c
  have hPx0 : P x0 := ⟨hx0b, hx0a, by omega⟩
  have hx0n : x0 ≤ n := by omega
  set x := Nat.findGreatest P n with hxdef
  have hPx : P x := Nat.findGreatest_spec hx0n hPx0
  obtain ⟨hok, h49, hlo⟩ := hPx
  -- the next allowed centre x + g violates lo ≤ n
  obtain ⟨g, hg6, hg1, hokg⟩ := table_gap r hr8 (x % 8) (Nat.mod_lt _ (by norm_num))
  have hokg' : okClass r ((x + g) % 8) = true := by rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hokg
  have hlo_mono : x + g ≤ n := by
    have : 3 * x + 3 * (x + d) ≤ lo x d := by simp only [lo, base]; omega
    omega
  have hnot : ¬ P (x + g) := Nat.findGreatest_is_greatest (by omega) hlo_mono
  have hlt : n < lo (x + g) d := by
    simp only [hP, not_and, not_le] at hnot
    exact hnot hokg' (by omega)
  have hov := overlap12 x d g h49 hd1 hd4 (by omega)
  -- n ≡ base ≡ hi (mod 8), so n ≤ hi
  have hbm : base x d % 8 = r := by rw [hdd]; exact base_mod x r hr8 hok
  have hbase_le : base x d ≤ n := le_trans (Nat.le_add_right _ _) hlo
  have hn_hi : n ≤ hi x d := by
    simp only [hi] at hov ⊢
    omega
  set M := (n - base x d) / 8 with hM
  have hnM : n = base x d + 8 * M := by omega
  have hM1 : (x + d) * (x - 1) ≤ M := by simp only [lo] at hlo; omega
  have hM2 : M ≤ x * ((x ^ 2 - 3) / 8) := by simp only [hi] at hn_hi; omega
  rw [hnM]
  exact twelve_window x d M (by omega) hd1 (by rw [hdd]; exact coprime_of_ok x r hr8 hok) hM1 hM2

end Tetrahedral

#print axioms Tetrahedral.twelve_large
