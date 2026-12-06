import Proofs.Uniform.BandCount

/-!
# A stronger kernel-checked band density: all even roots below a power of two

For `E = 2^e` with `E ∣ H`, the integers `tet(2x) + 6·tet(H) + H·m` (`x < E`) are distinct for distinct `(x, m)`:
`n ≡ tet(2x) (mod E)` and `x ↦ tet(2x)` permutes residues mod `E` (`tet_two_mod_inj`).
`m` runs over blocks of 32 with `m mod 32 ∈ C₃₂` (23 classes: `m mod 8 ∈ {1,2,3,5,6}` or `m mod 32 ∈ {4,12,20}`),
all non-exceptional; `m ≤ H²` and `six_of_divisor` give six terms, the seventh is `tet(2x)`.

With `D = 2^j` (`g = 4D`): family A: `E = H = 16D = 4g`, `m < 256D²`; family B: `E = 8D`, `H = 24D = 6g`, `m < 448D²`.
They lie in disjoint parts of `[50g³, 400g³)` and give `16D·23·8D² + 8D·23·14D² = 5520 D³ = (69/280)·350 g³`.
-/

namespace Tetrahedral

open Simplex

def P32 (m : ℕ) : Prop := P8 m ∨ m % 32 = 4 ∨ m % 32 = 12 ∨ m % 32 = 20

instance : DecidablePred P32 := fun m => by unfold P32 P8; infer_instance

lemma P32_shift (m b : ℕ) : P32 (m + 32 * b) ↔ P32 m := by unfold P32 P8; omega

lemma block23 (b : ℕ) : ((Finset.Ico (32 * b) (32 * b + 32)).filter P32).card = 23 := by
  have : (Finset.Ico (32 * b) (32 * b + 32)).filter P32 = ((Finset.range 32).filter P32).image (· + 32 * b) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨x - 32 * b, ⟨by omega, by rw [← P32_shift _ b, show x - 32 * b + 32 * b = x by omega]; exact h3⟩, by omega⟩
    · rintro ⟨y, ⟨hy, hP⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, (P32_shift y b).mpr hP⟩
  rw [this, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; decide

lemma blocks32_card (a c : ℕ) : ((Finset.Ico (32 * a) (32 * (a + c))).filter P32).card = 23 * c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hs : Finset.Ico (32 * a) (32 * (a + (c + 1))) =
        Finset.Ico (32 * a) (32 * (a + c)) ∪ Finset.Ico (32 * (a + c)) (32 * (a + c) + 32) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1
    rw [hs, Finset.filter_union, Finset.card_union_of_disjoint, ih, block23]
    · ring
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma notExc_of_P32 (m : ℕ) (h : P32 m) : NotExc m := by
  rcases h with h | h
  · exact notExc_of_P8 m h
  · intro e l he
    rcases e with _ | _ | e
    · simp at he; omega
    · simp at he; omega
    · have : 16 ∣ m := ⟨4 ^ e * (8 * l + 7), by rw [he, pow_succ, pow_succ]; ring⟩
      omega

def fam2 (E H a b : ℕ) : Finset ℕ :=
  ((Finset.range E) ×ˢ ((Finset.Ico (32 * a) (32 * b)).filter P32)).image
    (fun p => tet (2 * p.1) + 6 * tet H + H * p.2)

lemma fam2_card (e h a b : ℕ) (hh : 0 < h) (hab : a ≤ b) :
    (fam2 (2 ^ e) (h * 2 ^ e) a b).card = 2 ^ e * (23 * (b - a)) := by
  unfold fam2
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  · have := blocks32_card a (b - a); rw [show a + (b - a) = b by omega] at this; rw [this]
  · rintro ⟨t, m⟩ ht ⟨t', m'⟩ ht' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at ht ht'
    simp only at he
    obtain ⟨c1, hc1⟩ : 2 ^ e ∣ 6 * tet (h * 2 ^ e) := by
      rw [six_mul_tet (h * 2 ^ e)]; exact ⟨(h * 2 ^ e + 1) * h * (h * 2 ^ e - 1), by ring⟩
    have he' : tet (2 * t) + 2 ^ e * (c1 + h * m) = tet (2 * t') + 2 ^ e * (c1 + h * m') := by
      rw [← hc1] at *; nlinarith [he]
    have hmod : tet (2 * t) % 2 ^ e = tet (2 * t') % 2 ^ e := by
      have := congrArg (· % 2 ^ e) he'; simpa [Nat.add_mul_mod_self_left] using this
    have htt := tet_two_mod_inj e t t' hmod
    rw [Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt ht'.1] at htt
    subst htt
    have : h * 2 ^ e * m = h * 2 ^ e * m' := by omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h * 2 ^ e) this
    simp [this]

lemma fam2_seven (E H a b : ℕ) (hb : 32 * b ≤ H ^ 2) : ∀ n ∈ fam2 E H a b, SumOfAtMost 3 7 n := by
  intro n hn
  simp only [fam2, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Ico] at hn
  obtain ⟨⟨t, m⟩, ⟨_, ⟨_, hm⟩, hP⟩, rfl⟩ := hn
  have h6 := six_of_divisor (6 * tet H + H * m) H m (by omega) (notExc_of_P32 m hP) rfl
  have := seven_of_six_add _ (2 * t) h6
  rwa [show tet (2 * t) + (6 * tet H + H * m) = tet (2 * t) + 6 * tet H + H * m by ring] at this

lemma fam2_range (E H a b : ℕ) :
    ∀ n ∈ fam2 E H a b, (H : ℤ) ^ 3 - H + H * (32 * a) ≤ n ∧
      3 * (n : ℤ) < 4 * (E : ℤ) ^ 3 + 3 * ((H : ℤ) ^ 3 - H + H * (32 * b)) := by
  intro n hn
  simp only [fam2, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Ico] at hn
  obtain ⟨⟨t, m⟩, ⟨ht, ⟨hm1, hm2⟩, _⟩, rfl⟩ := hn
  have h6 := six_mul_tet_int H
  have hl := tet_two_lt t E ht
  have hlz : (3 * tet (2 * t) : ℤ) < 4 * (E : ℤ) ^ 3 := by exact_mod_cast hl
  have hm1z : ((32 * a : ℕ) : ℤ) ≤ m := by exact_mod_cast hm1
  have hm2z : (m : ℤ) < ((32 * b : ℕ) : ℤ) := by exact_mod_cast hm2
  have hH : (0 : ℤ) ≤ H := by positivity
  push_cast at hm1z hm2z ⊢
  constructor
  · nlinarith [Nat.zero_le (tet (2 * t))]
  · nlinarith

open Classical in
/-- **Uniform band density, 69/280 ≈ 24.64% (kernel-checked).**  For every `j ≥ 1`, with `D = 2^j`, `g = 4D`:
at least `5520 D³ = (69/280)·350 g³` of the `350 g³ = 22400 D³` integers in `[50g³, 400g³)` are sums of at most
seven tetrahedral numbers. -/
theorem band_density2 (j : ℕ) (hj : 1 ≤ j) :
    5520 * (2 ^ j) ^ 3 ≤
      ((Finset.Ico (3200 * (2 ^ j) ^ 3) (25600 * (2 ^ j) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  set D := 2 ^ j with hDdef
  have hD2 : 2 ≤ D := by
    rw [hDdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hDz : (2 : ℤ) ≤ D := by exact_mod_cast hD2
  have hD2' : (1 : ℤ) ≤ (D : ℤ) ^ 2 := by nlinarith
  have hD3 : (D : ℤ) ≤ (D : ℤ) ^ 3 := by
    have : (D : ℤ) ^ 3 = (D : ℤ) * (D : ℤ) ^ 2 := by ring
    rw [this]; nlinarith
  have eA : 2 ^ (j + 4) = 16 * D := by rw [hDdef, pow_add]; ring
  have eB : 2 ^ (j + 3) = 8 * D := by rw [hDdef, pow_add]; ring
  set FA := fam2 (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) 0 (8 * D ^ 2)
  set FB := fam2 (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) 0 (14 * D ^ 2)
  have cA := fam2_card (j + 4) 1 0 (8 * D ^ 2) (by norm_num) (by positivity)
  have cB := fam2_card (j + 3) 3 0 (14 * D ^ 2) (by norm_num) (by positivity)
  have sA := fam2_seven (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) 0 (8 * D ^ 2) (by rw [eA]; nlinarith)
  have sB := fam2_seven (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) 0 (14 * D ^ 2) (by rw [eB]; nlinarith)
  have rA := fam2_range (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) 0 (8 * D ^ 2)
  have rB := fam2_range (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) 0 (14 * D ^ 2)
  have hEA : (2 : ℤ) ^ (j + 4) = 16 * (D : ℤ) := by exact_mod_cast eA
  have hEB : (2 : ℤ) ^ (j + 3) = 8 * (D : ℤ) := by exact_mod_cast eB
  push_cast at rA rB
  simp only [hEA, hEB] at rA rB
  have sub : ∀ F : Finset ℕ, (∀ n ∈ F, SumOfAtMost 3 7 n) → (∀ n ∈ F, (3200 * D ^ 3 : ℤ) ≤ n) →
      (∀ n ∈ F, 3 * (n : ℤ) < 3 * (25600 * D ^ 3)) →
      F ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro F hs hl hu n hn
    have a1 := hl n hn; have a2 := hu n hn
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by exact_mod_cast a1, ?_⟩, hs n hn⟩
    have : (n : ℤ) < 25600 * D ^ 3 := by omega
    exact_mod_cast this
  have U : FA ∪ FB ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    refine Finset.union_subset ?_ ?_
    · exact sub _ sA (fun n hn => by have := (rA n hn).1; nlinarith) (fun n hn => by have := (rA n hn).2; nlinarith)
    · exact sub _ sB (fun n hn => by have := (rB n hn).1; nlinarith) (fun n hn => by have := (rB n hn).2; nlinarith)
  have dAB : Disjoint FA FB := disjoint_of_bounds _ _ (40960 * (D : ℤ) ^ 3) (13824 * (D : ℤ) ^ 3 - 24 * D)
    (fun n hn => by have := (rA n hn).2; nlinarith) (fun n hn => by have := (rB n hn).1; nlinarith) (by nlinarith)
  have hc := Finset.card_le_card U
  rw [Finset.card_union_of_disjoint dAB, cA, cB, eA, eB] at hc
  have : 16 * D * (23 * (8 * D ^ 2 - 0)) + 8 * D * (23 * (14 * D ^ 2 - 0)) = 5520 * D ^ 3 := by
    simp only [Nat.sub_zero]; ring
  omega

end Tetrahedral
