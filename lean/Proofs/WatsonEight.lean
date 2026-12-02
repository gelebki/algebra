import Proofs.Watson
import Proofs.TetrahedralTwelveSmall

/-!
# Watson (1952): every natural number is a sum of at most eight tetrahedral numbers

Write `cub x = x³ − x = 6·tet x`.

1. **Two terms fix the residue (Watson's Lemma 2, for the moduli we use).** For `d` coprime to 30
   with `x³ − x + y³ − y` taking every value mod `d` (checked by the kernel for the finitely many
   `d` we need), and every `a ≥ 2`, every residue mod `m = 5ᵃ·d` is `cub x + cub y` with
   `x, y < 3m/5`. Proof: Chinese remainder theorem for `5·d`, then lifting `5ᵏd → 5ᵏ⁺¹d`:
   `cub (x + i·m') ≡ cub x + i·m'·(3x² − 1) (mod 5m')`, and `3x² − 1` is never divisible by 5,
   so some `i, j ∈ {0,1,2}` fix the next digit.
2. **Lemma 3** (`watson_six` from `Proofs.Watson`): six more terms for the rest.
3. **Covering.** Moduli `5ʲ·25c` for 28 values of `c` (between 49 and 239) overlap, covering all
   `n ≥ 362138329`.
4. **Small n.** Subtract the largest tetrahedral number three times (remainder < 990), and every
   number below 990 is a sum of at most five (kernel-checked).
-/

namespace Tetrahedral

open Simplex

/-! ### Residues of `x³ − x + y³ − y` -/

/-- `cub x = x³ − x`. -/
def cub (x : ℕ) : ℤ := (x : ℤ) ^ 3 - x

/-- Every residue mod `m` is `cub x + cub y`. -/
def Surj (m : ℕ) : Prop := ∀ r : ℤ, ∃ x y : ℕ, (m : ℤ) ∣ cub x + cub y - r

lemma cub_mod (m x : ℕ) : (m : ℤ) ∣ cub (x % m) - cub x := by
  have h : ((x % m : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD m] := by
    rw [Int.natCast_mod]; exact Int.mod_modEq _ _
  have := ((h.pow 3).sub h).symm.dvd
  simpa [cub] using this

lemma cub_cong (m u v : ℕ) (h : u ≡ v [MOD m]) : (m : ℤ) ∣ cub u - cub v := by
  have h1 := cub_mod m u
  have h2 := cub_mod m v
  have e : cub u - cub v = (cub (v % m) - cub v) - (cub (u % m) - cub u) := by
    rw [show u % m = v % m from h]; ring
  rw [e]; exact dvd_sub h2 h1

/-- Chinese remainder theorem. -/
lemma surj_mul (a b : ℕ) (hab : Nat.Coprime a b) (ha : Surj a) (hb : Surj b) : Surj (a * b) := by
  intro r
  obtain ⟨x1, y1, h1⟩ := ha r
  obtain ⟨x2, y2, h2⟩ := hb r
  obtain ⟨x, hxa, hxb⟩ := Nat.chineseRemainder hab x1 x2
  obtain ⟨y, hya, hyb⟩ := Nat.chineseRemainder hab y1 y2
  refine ⟨x, y, ?_⟩
  have e : ∀ u v : ℕ, cub x + cub y - r = (cub u + cub v - r) + (cub x - cub u) + (cub y - cub v) :=
    fun u v => by ring
  have hA : (a : ℤ) ∣ cub x + cub y - r := by
    rw [e x1 y1]; exact dvd_add (dvd_add h1 (cub_cong a x x1 hxa)) (cub_cong a y y1 hya)
  have hB : (b : ℤ) ∣ cub x + cub y - r := by
    rw [e x2 y2]; exact dvd_add (dvd_add h2 (cub_cong b x x2 hxb)) (cub_cong b y y2 hyb)
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  push_cast
  exact hc.mul_dvd hA hB

/-- Mod 5, `3x² − 1` is never 0. -/
lemma not_five_dvd (x : ℕ) : ¬ (5 : ℤ) ∣ 3 * (x : ℤ) ^ 2 - 1 := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (3 * (x : ℤ) ^ 2 - 1) 5
  push_cast at h
  rw [← h]
  generalize (x : ZMod 5) = z
  revert z; decide

lemma five_step : ∀ c a b : ZMod 5, a ≠ 0 → b ≠ 0 →
    ∃ i j : Fin 3, c + ((i : ℕ) : ZMod 5) * a + ((j : ℕ) : ZMod 5) * b = 0 := by decide

/-- **Lifting with small solutions.** If `5 ∣ m'` and every residue mod `m'` is `cub x + cub y`,
then every residue mod `5m'` is `cub x + cub y` with `x, y < 3m'`. -/
theorem lift (m' : ℕ) (hm : 0 < m') (h5 : 5 ∣ m') (hS : Surj m') (r : ℤ) :
    ∃ x y : ℕ, x < 3 * m' ∧ y < 3 * m' ∧ ((5 * m' : ℕ) : ℤ) ∣ cub x + cub y - r := by
  obtain ⟨x1, y1, h1⟩ := hS r
  set x0 := x1 % m' with hx0d
  set y0 := y1 % m' with hy0d
  have hx0 : x0 < m' := Nat.mod_lt _ hm
  have hy0 : y0 < m' := Nat.mod_lt _ hm
  have h0 : (m' : ℤ) ∣ cub x0 + cub y0 - r := by
    have e : cub x0 + cub y0 - r = (cub x1 + cub y1 - r) + (cub x0 - cub x1) + (cub y0 - cub y1) := by
      ring
    rw [e]; exact dvd_add (dvd_add h1 (cub_mod m' x1)) (cub_mod m' y1)
  obtain ⟨c, hc⟩ := h0
  obtain ⟨k, hk⟩ := h5
  set a : ℤ := 3 * (x0 : ℤ) ^ 2 - 1 with ha
  set b : ℤ := 3 * (y0 : ℤ) ^ 2 - 1 with hb
  have ha5 : ((a : ℤ) : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast not_five_dvd x0
  have hb5 : ((b : ℤ) : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast not_five_dvd y0
  obtain ⟨i, j, hij⟩ := five_step (c : ZMod 5) _ _ ha5 hb5
  have ht : (5 : ℤ) ∣ c + (i : ℕ) * a + (j : ℕ) * b := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (c + (i : ℕ) * a + (j : ℕ) * b) 5).mp
      (by push_cast; exact hij)
    exact_mod_cast this
  obtain ⟨t, ht⟩ := ht
  have hi : (i : ℕ) ≤ 2 := by omega
  have hj : (j : ℕ) ≤ 2 := by omega
  refine ⟨x0 + (i : ℕ) * m', y0 + (j : ℕ) * m', by nlinarith, by nlinarith, ?_⟩
  set I : ℕ := (i : ℕ)
  set J : ℕ := (j : ℕ)
  refine ⟨t + k * (3 * x0 * I ^ 2 + I ^ 3 * m' + 3 * y0 * J ^ 2 + J ^ 3 * m'), ?_⟩
  have hk' : (m' : ℤ) = 5 * k := by exact_mod_cast hk
  simp only [cub] at hc ⊢
  push_cast
  linear_combination hc + (m' : ℤ) * ht +
    (m' : ℤ) * (3 * x0 * I ^ 2 + I ^ 3 * m' + 3 * y0 * J ^ 2 + J ^ 3 * m') * hk'

lemma surj_pow (d : ℕ) (hd : 0 < d) (hS : Surj (5 * d)) : ∀ a : ℕ, Surj (5 ^ (a + 1) * d) := by
  intro a
  induction a with
  | zero => simpa using hS
  | succ a ih =>
    intro r
    obtain ⟨x, y, -, -, h⟩ := lift (5 ^ (a + 1) * d) (by positivity)
      (Dvd.dvd.mul_right (dvd_pow_self 5 (by omega)) d) ih r
    exact ⟨x, y, by rw [pow_succ]; convert h using 2; ring⟩

/-- **Watson's Lemma 2 for our moduli.** For `a ≥ 2`, every residue mod `m = 5ᵃ·d` is
`cub x + cub y` with `5x < 3m` and `5y < 3m`. -/
theorem small_sol (a d : ℕ) (ha : 2 ≤ a) (hd : 0 < d) (hS : Surj (5 * d)) (r : ℤ) :
    ∃ x y : ℕ, 5 * x < 3 * (5 ^ a * d) ∧ 5 * y < 3 * (5 ^ a * d) ∧
      ((5 ^ a * d : ℕ) : ℤ) ∣ cub x + cub y - r := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  obtain ⟨x, y, hx, hy, h⟩ := lift (5 ^ (b + 1) * d) (by positivity)
    (Dvd.dvd.mul_right (dvd_pow_self 5 (by omega)) d) (surj_pow d hd hS b) r
  have e : 5 ^ (b + 2) * d = 5 * (5 ^ (b + 1) * d) := by ring
  refine ⟨x, y, by rw [e]; omega, by rw [e]; omega, by rw [e]; exact h⟩

/-! ### Kernel check that `x³ − x + y³ − y` covers every residue mod `d` -/

def anyBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => f k || anyBelow f k

lemma anyBelow_spec (f : ℕ → Bool) (N : ℕ) (h : anyBelow f N = true) : ∃ k < N, f k = true := by
  induction N with
  | zero => simp [anyBelow] at h
  | succ N ih =>
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨N, by omega, h⟩
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, by omega, hk'⟩

/-- For every `r < d`, search `x, y < d` with `x³ + (d−1)x + y³ + (d−1)y ≡ r (mod d)`. -/
def surjCheck (d : ℕ) : Bool :=
  allBelow' (fun r => anyBelow (fun x => anyBelow (fun y =>
    (x ^ 3 + (d - 1) * x + y ^ 3 + (d - 1) * y) % d == r) d) d) d

lemma surj_of_check (d : ℕ) (hd : 0 < d) (h : surjCheck d = true) : Surj d := by
  intro r
  have hr0 : 0 ≤ r % d := Int.emod_nonneg r (by exact_mod_cast hd.ne')
  have hrd : r % d < d := Int.emod_lt_of_pos r (by exact_mod_cast hd)
  have hr'd : (r % d).toNat < d := by omega
  obtain ⟨x, -, hx⟩ := anyBelow_spec _ _ (allBelow'_spec _ _ h _ hr'd)
  obtain ⟨y, -, hy⟩ := anyBelow_spec _ _ hx
  simp only [beq_iff_eq] at hy
  refine ⟨x, y, ?_⟩
  set A := x ^ 3 + (d - 1) * x + y ^ 3 + (d - 1) * y with hA
  have h1 : ((A : ℕ) : ℤ) % d = r % d := by
    rw [← Int.natCast_mod, hy, Int.toNat_of_nonneg hr0]
  have h2 : (d : ℤ) ∣ r - A := Int.ModEq.dvd h1
  have h3 : ((A : ℕ) : ℤ) = cub x + cub y + d * (x + y) := by
    rw [hA]; push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; unfold cub; ring
  have e : cub x + cub y - r = -(r - A) - d * (x + y) := by rw [h3]; ring
  rw [e]
  exact dvd_sub (dvd_neg.mpr h2) (dvd_mul_right _ _)

lemma surj_five : Surj 5 := surj_of_check 5 (by norm_num) (by decide +kernel)

/-! ### The moduli -/

/-- Moduli `5^e · d`, increasing from 1225 = 25·49; the next one after the list is 6125 = 5·1225. -/
def mods : List (ℕ × ℕ) :=
  [(2, 49), (2, 53), (3, 11), (2, 59), (2, 61), (3, 13), (2, 67), (2, 71), (2, 73), (2, 79),
   (3, 17), (2, 91), (2, 97), (2, 103), (2, 109), (3, 23), (2, 121), (2, 127), (2, 137), (3, 29),
   (3, 31), (2, 167), (2, 179), (2, 193), (3, 41), (2, 221), (2, 239)]

def modsGood : Bool :=
  mods.all (fun p => decide (2 ≤ p.1) && Nat.gcd p.2 30 == 1 && decide (0 < p.2) && surjCheck p.2)

set_option maxRecDepth 100000 in
lemma modsGood_true : modsGood = true := by decide +kernel

lemma mods_spec (p : ℕ × ℕ) (hp : p ∈ mods) :
    2 ≤ p.1 ∧ Nat.Coprime p.2 30 ∧ 0 < p.2 ∧ Surj p.2 := by
  have := List.all_eq_true.mp modsGood_true p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, surj_of_check _ this.1.2 this.2⟩

/-- Consecutive values overlap: `197·b³ < 250·a³`, ending at `top`. -/
def chainOK : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: L, t => decide (197 * (L.headD t) ^ 3 < 250 * a ^ 3) && chainOK L t

lemma chainOK_cons (a t : ℕ) (L : List ℕ) :
    chainOK (a :: L) t = true ↔ 197 * (L.headD t) ^ 3 < 250 * a ^ 3 ∧ chainOK L t = true := by
  simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq]

lemma scale (a b s : ℕ) (hs : 0 < s) (h : 197 * b ^ 3 < 250 * a ^ 3) :
    197 * (b * s) ^ 3 < 250 * (a * s) ^ 3 := by
  calc 197 * (b * s) ^ 3 = (197 * b ^ 3) * s ^ 3 := by ring
    _ < (250 * a ^ 3) * s ^ 3 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 250 * (a * s) ^ 3 := by ring

lemma chain_cover (t s X : ℕ) (hs : 0 < s) : ∀ (L : List ℕ) (a : ℕ), chainOK (a :: L) t = true →
    197 * (a * s) ^ 3 < X → X ≤ 197 * (t * s) ^ 3 →
    ∃ v ∈ a :: L, 197 * (v * s) ^ 3 < X ∧ X < 250 * (v * s) ^ 3 := by
  intro L
  induction L with
  | nil =>
    intro a h hlo hhi
    rw [chainOK_cons] at h
    replace h := h.1
    simp only [List.headD_nil] at h
    exact ⟨a, by simp, hlo, lt_of_le_of_lt hhi (scale a t s hs h)⟩
  | cons b L ih =>
    intro a h hlo hhi
    rw [chainOK_cons] at h
    simp only [List.headD_cons] at h
    by_cases hx : X < 250 * (a * s) ^ 3
    · exact ⟨a, by simp, hlo, hx⟩
    · obtain ⟨v, hv, h1, h2⟩ := ih b h.2 (by have := scale a b s hs h.1; omega) hhi
      exact ⟨v, List.mem_cons_of_mem _ hv, h1, h2⟩

def modVals : List ℕ := mods.map (fun p => 5 ^ p.1 * p.2)

lemma modVals_eq : modVals = 1225 :: modVals.tail := by decide

lemma chain_true : chainOK modVals 6125 = true := by decide +kernel

/-- Every `n ≥ 362138329` lies in the range of some modulus `m = 5^a·d` from the list. -/
lemma cover (n : ℕ) (hn : 362138329 ≤ n) : ∃ a d : ℕ, 2 ≤ a ∧ Nat.Coprime d 30 ∧ 0 < d ∧
    Surj d ∧ 197 * (5 ^ a * d) ^ 3 < 1000 * n ∧ 4 * n < (5 ^ a * d) ^ 3 := by
  classical
  set Q : ℕ → Prop := fun j => 197 * (1225 * 5 ^ j) ^ 3 < 1000 * n with hQ
  have hQ0 : Q 0 := by simp only [hQ]; omega
  set j := Nat.findGreatest Q n with hj
  have hQj : Q j := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hQ0
  have hjn : j + 1 ≤ n := by
    have h1 : j < 5 ^ j := Nat.lt_pow_self (by norm_num)
    have h2 : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by norm_num)
    simp only [hQ] at hQj
    have : 5 ^ j ≤ (5 ^ j) ^ 3 := Nat.le_self_pow (by norm_num) _
    nlinarith
  have hQj1 : ¬ Q (j + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) hjn
  simp only [hQ, not_lt] at hQj hQj1
  have hs : 0 < 5 ^ j := by positivity
  have hhi : 1000 * n ≤ 197 * (6125 * 5 ^ j) ^ 3 := by
    rw [show 6125 * 5 ^ j = 1225 * 5 ^ (j + 1) by ring]; exact hQj1
  obtain ⟨v, hv, h1, h2⟩ := chain_cover 6125 (5 ^ j) (1000 * n) hs modVals.tail 1225
    (by rw [← modVals_eq]; exact chain_true) hQj hhi
  rw [← modVals_eq, modVals, List.mem_map] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨he, hc, hd, hS⟩ := mods_spec p hp
  refine ⟨p.1 + j, p.2, by omega, hc, hd, hS, ?_, ?_⟩
  · rw [pow_add, show 5 ^ p.1 * 5 ^ j * p.2 = 5 ^ p.1 * p.2 * 5 ^ j by ring]; exact h1
  · rw [pow_add, show 5 ^ p.1 * 5 ^ j * p.2 = 5 ^ p.1 * p.2 * 5 ^ j by ring]; omega

/-! ### Large n -/

theorem eight_of_modulus (a d n : ℕ) (ha : 2 ≤ a) (hcop : Nat.Coprime d 30) (hd0 : 0 < d)
    (hS : Surj d) (hlo : 197 * (5 ^ a * d) ^ 3 < 1000 * n) (hhi : 4 * n < (5 ^ a * d) ^ 3) :
    SumOfAtMost 3 8 n := by
  have hS5 : Surj (5 * d) :=
    surj_mul 5 d (Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (by norm_num) hcop)) surj_five hS
  obtain ⟨x, y, hx, hy, hdvd⟩ := small_sol a d ha hd0 hS5 (6 * n)
  set m := 5 ^ a * d with hm
  have hcop6 : Nat.Coprime m 6 :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left a (by norm_num),
      Nat.Coprime.coprime_dvd_right (by norm_num) hcop⟩
  have hodd : m % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 6 by norm_num) hcop6
    rw [Nat.Coprime, Nat.gcd_eq_right h2] at this
    omega
  have h6x := six_mul_tet_int x
  have h6y := six_mul_tet_int y
  have hd' : (m : ℤ) ∣ ((tet x : ℤ) + tet y - n) * 6 := by
    have e : ((tet x : ℤ) + tet y - n) * 6 = cub x + cub y - 6 * n := by
      unfold cub; linear_combination h6x + h6y
    rw [e]; exact_mod_cast hdvd
  have hcz : IsCoprime (m : ℤ) 6 := by
    have := Nat.isCoprime_iff_coprime.mpr hcop6
    exact_mod_cast this
  have hd'' : (m : ℤ) ∣ (tet x : ℤ) + tet y - n := hcz.dvd_of_dvd_mul_right hd'
  -- size bounds
  have bx : ((5 * x) ^ 3 : ℕ) < (3 * m) ^ 3 := Nat.pow_lt_pow_left hx (by norm_num)
  have by' : ((5 * y) ^ 3 : ℕ) < (3 * m) ^ 3 := Nat.pow_lt_pow_left hy (by norm_num)
  have bx' : (125 : ℤ) * x ^ 3 < 27 * m ^ 3 := by
    have : (((5 * x) ^ 3 : ℕ) : ℤ) < (((3 * m) ^ 3 : ℕ) : ℤ) := by exact_mod_cast bx
    push_cast at this; linarith
  have by'' : (125 : ℤ) * y ^ 3 < 27 * m ^ 3 := by
    have : (((5 * y) ^ 3 : ℕ) : ℤ) < (((3 * m) ^ 3 : ℕ) : ℤ) := by exact_mod_cast by'
    push_cast at this; linarith
  have hlo' : (197 : ℤ) * m ^ 3 < 1000 * n := by exact_mod_cast hlo
  have hhi' : (4 : ℤ) * n < m ^ 3 := by exact_mod_cast hhi
  have hx0 : (0 : ℤ) ≤ x := by positivity
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hm3 : (0 : ℤ) ≤ (m : ℤ) ^ 3 := by positivity
  have hsum : (tet x : ℤ) + tet y ≤ n := by linarith
  have hsumN : tet x + tet y ≤ n := by exact_mod_cast hsum
  set N := n - (tet x + tet y) with hN
  have hNz : (N : ℤ) = n - (tet x + tet y) := by rw [hN]; push_cast [hsumN]; ring
  have hdivN : m ∣ N := by
    have : (m : ℤ) ∣ (N : ℤ) := by
      rw [hNz, show (n : ℤ) - (tet x + tet y) = -((tet x : ℤ) + tet y - n) by ring]
      exact dvd_neg.mpr hd''
    exact_mod_cast this
  have hN1 : m ^ 3 < 8 * N := by
    have : ((m : ℤ)) ^ 3 < 8 * N := by rw [hNz]; nlinarith
    exact_mod_cast this
  have hN2 : 4 * N < m ^ 3 := by
    have : (4 : ℤ) * N < (m : ℤ) ^ 3 := by rw [hNz]; linarith [Int.natCast_nonneg (tet x), Int.natCast_nonneg (tet y)]
    exact_mod_cast this
  have six := watson_six m N hodd hdivN hN1 hN2
  have two : SumOfAtMost 3 2 (tet x + tet y) := by
    have := sumOfAtMost_of_tets [x, y] (tet x + tet y) (by simp)
    simpa using this
  have := SumOfAtMost.add' two six
  rw [show tet x + tet y + N = n by omega] at this
  simpa using this

theorem eight_large (n : ℕ) (hn : 362138329 ≤ n) : SumOfAtMost 3 8 n := by
  obtain ⟨a, d, ha, hc, hd, hS, hlo, hhi⟩ := cover n hn
  exact eight_of_modulus a d n ha hc hd hS hlo hhi

/-! ### Small n -/

/-- Tetrahedral numbers up to 969, largest first. -/
def tets990 : List ℕ := (List.range 17).reverse.map (entry 3)

set_option maxRecDepth 100000 in
lemma five_check : allBelow' (go tets990 5) 990 = true := by decide +kernel

lemma five_below (r : ℕ) (hr : r < 990) : SumOfAtMost 3 5 r := by
  obtain ⟨l, hl, hmem, hsum⟩ := (go_iff tets990 5 r).mp (allBelow'_spec _ _ five_check r hr)
  refine ⟨l, hl, fun v hv => ?_, hsum⟩
  have := hmem v hv
  simp only [tets990, List.mem_map, List.mem_reverse, List.mem_range] at this
  obtain ⟨i, -, rfl⟩ := this
  exact (isEntry_iff 3 _).mpr ⟨i, rfl⟩

/-- Subtract the largest tetrahedral number `C(j,3) ≤ n`: if `n < C(J+1,3)`, the remainder is
below `C(J,2)`. -/
lemma reduce (J s : ℕ) (hJ : 3 ≤ J) (h : ∀ r < J.choose 2, SumOfAtMost 3 s r) (n : ℕ)
    (hn : n < (J + 1).choose 3) : SumOfAtMost 3 (s + 1) n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · exact ⟨[], by simp, by simp, by simp⟩
  set P : ℕ → Prop := fun j => j.choose 3 ≤ n with hP
  have hP3 : P 3 := by simp only [hP, Nat.choose_self]; omega
  set j := Nat.findGreatest P J with hj
  have hj3 : 3 ≤ j := Nat.le_findGreatest hJ hP3
  have hPj : P j := Nat.findGreatest_spec (m := 3) hJ hP3
  have hjJ : j ≤ J := Nat.findGreatest_le J
  have hnext : n < (j + 1).choose 3 := by
    rcases Nat.lt_or_ge j J with hlt | hge
    · have := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (by omega : j + 1 ≤ J)
      simp only [hP, not_le] at this
      exact this
    · rwa [show j = J by omega]
  have hpascal : (j + 1).choose 3 = j.choose 2 + j.choose 3 := Nat.choose_succ_succ' j 2
  have hgap : j.choose 2 ≤ J.choose 2 := Nat.choose_le_choose 2 hjJ
  simp only [hP] at hPj
  have hone : SumOfAtMost 3 1 (j.choose 3) := ⟨[j.choose 3], by simp, by
    intro v hv; simp at hv; subst hv; exact ⟨j, hj3, rfl⟩, by simp⟩
  have := SumOfAtMost.add' hone (h (n - j.choose 3) (by omega))
  rw [show j.choose 3 + (n - j.choose 3) = n by omega, add_comm] at this
  exact this

lemma c45 : (45 : ℕ).choose 2 = 990 := by decide
lemma c46 : (46 : ℕ).choose 3 = 15180 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma c172 : (172 : ℕ).choose 2 = 14706 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma c173 : (173 : ℕ).choose 3 = 848046 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma c1296 : (1296 : ℕ).choose 2 = 839160 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
lemma c1297 : (1297 : ℕ).choose 3 = 362796840 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

lemma six_below (n : ℕ) (hn : n < 15180) : SumOfAtMost 3 6 n :=
  reduce 45 5 (by norm_num) (fun r hr => five_below r (by rw [c45] at hr; exact hr)) n
    (by rw [c46]; exact hn)

lemma seven_below (n : ℕ) (hn : n < 848046) : SumOfAtMost 3 7 n :=
  reduce 172 6 (by norm_num) (fun r hr => six_below r (by rw [c172] at hr; omega)) n
    (by rw [c173]; exact hn)

theorem eight_small (n : ℕ) (hn : n < 362138329) : SumOfAtMost 3 8 n :=
  reduce 1296 7 (by norm_num) (fun r hr => seven_below r (by rw [c1296] at hr; omega)) n
    (by rw [c1297]; omega)

/-- **Watson (1952): every natural number is a sum of at most eight tetrahedral numbers.** -/
theorem eight (n : ℕ) : SumOfAtMost 3 8 n := by
  rcases Nat.lt_or_ge n 362138329 with h | h
  · exact eight_small n h
  · exact eight_large n h

end Tetrahedral

#print axioms Tetrahedral.eight
