import Proofs.Uniform.BandCount3

/-!
# Band density 32/105: a third family on the scale `H = 6g`

`e₀ = 8D = 2g`, `H = 3e₀`.  Family C: `n = tet(2(t+e₀)) + 6tet(H) + Hm`, `t < e₀`, `m < 256D²` non-exceptional,
`tet(2(t+e₀)) ≢ tet(2t) (mod 3)`.  `n mod e₀` determines `t` (shift lemma), so C is injective in `(t, m)`, and a
common element with family B (index `t' < e₀`) would force `t' = t`, impossible modulo 3.  At least one of any three
consecutive `t` qualifies, so `≥ ⌊e₀/3⌋ ≥ 2D` values of `t` qualify; with `≥ 5/6` of the `m`,
C adds `≥ (1280/3) D³` integers: total `≥ 6400 D³ + (1280/3) D³ = (32/105)·22400 D³`.
-/

namespace Tetrahedral

open Simplex

/-- The quotient of the even-root shift: `tet(2(t+e)) ≡ tet(2t) (mod e)` for `e = 2^k`. -/
lemma tet_shift_mod (k t : ℕ) : tet (2 * (t + 2 ^ k)) % 2 ^ k = tet (2 * t) % 2 ^ k := by
  have hs := tet_two_shift t (2 ^ k) 1
  simp only [Nat.cast_one, one_mul] at hs
  have hd : ((2 ^ k : ℕ) : ℤ) ∣ 3 * ((tet (2 * (t + 2 ^ k)) : ℤ) - tet (2 * t)) := ⟨_, hs⟩
  have hc : IsCoprime ((2 ^ k : ℕ) : ℤ) 3 := by
    push_cast; exact IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
  have h2 := hc.dvd_of_dvd_mul_left hd
  have := (Nat.modEq_iff_dvd.mpr h2)
  exact this.symm

def condC (e t : ℕ) : Prop := ((tet (2 * (t + e)) : ℤ) - tet (2 * t)) % 3 ≠ 0

instance (e : ℕ) : DecidablePred (condC e) := fun t => by unfold condC; infer_instance

lemma pow2_zmod9 (k : ℕ) : (2 : ZMod 9) ^ k = 1 ∨ (2 : ZMod 9) ^ k = 2 ∨ (2 : ZMod 9) ^ k = 4 ∨
    (2 : ZMod 9) ^ k = 5 ∨ (2 : ZMod 9) ^ k = 7 ∨ (2 : ZMod 9) ^ k = 8 := by
  rw [← Nat.div_add_mod k 6, pow_add, pow_mul, show (2 : ZMod 9) ^ 6 = 1 by decide, one_pow, one_mul]
  have : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 6) <;> decide

lemma zmod9_block : ∀ a u : ZMod 9, (a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 7 ∨ a = 8) →
    a * (12 * u ^ 2 + 12 * a * u + 4 * a ^ 2 - 1) ≠ 0 ∨
    a * (12 * (u + 1) ^ 2 + 12 * a * (u + 1) + 4 * a ^ 2 - 1) ≠ 0 ∨
    a * (12 * (u + 2) ^ 2 + 12 * a * (u + 2) + 4 * a ^ 2 - 1) ≠ 0 := by decide

lemma condC_of (k t : ℕ) (h : ((2 ^ k : ℕ) : ZMod 9) * (12 * (t : ZMod 9) ^ 2 + 12 * (2 ^ k : ℕ) * t +
    4 * ((2 ^ k : ℕ) : ZMod 9) ^ 2 - 1) ≠ 0) : condC (2 ^ k) t := by
  intro h3
  apply h
  have hs := tet_two_shift t (2 ^ k) 1
  simp only [Nat.cast_one, one_mul] at hs
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h3
  have e9 : ((3 * ((tet (2 * (t + 2 ^ k)) : ℤ) - tet (2 * t)) : ℤ) : ZMod 9) = 0 := by
    rw [hc]; push_cast; rw [show (3 : ZMod 9) * (3 * c) = 9 * c by ring, show (9 : ZMod 9) = 0 from rfl, zero_mul]
  rw [hs] at e9
  push_cast at e9 ⊢
  linear_combination e9

lemma condC_block (k t : ℕ) : condC (2 ^ k) t ∨ condC (2 ^ k) (t + 1) ∨ condC (2 ^ k) (t + 2) := by
  have ha := pow2_zmod9 k
  have hb := zmod9_block ((2 : ZMod 9) ^ k) (t : ZMod 9) ha
  rcases hb with h | h | h
  · exact Or.inl (condC_of k t (by push_cast; exact h))
  · exact Or.inr (Or.inl (condC_of k (t + 1) (by push_cast; exact h)))
  · exact Or.inr (Or.inr (condC_of k (t + 2) (by push_cast; exact h)))

/-- At least `⌊e/3⌋` admissible `t < e`. -/
lemma condC_card (k : ℕ) : 2 ^ k / 3 ≤ ((Finset.range (2 ^ k)).filter (condC (2 ^ k))).card := by
  classical
  let f : ℕ → ℕ := fun b => if condC (2 ^ k) (3 * b) then 3 * b else if condC (2 ^ k) (3 * b + 1) then 3 * b + 1
    else 3 * b + 2
  have hf : ∀ b, 3 * b ≤ f b ∧ f b ≤ 3 * b + 2 ∧ condC (2 ^ k) (f b) := by
    intro b; simp only [f]
    rcases condC_block k (3 * b) with h | h | h
    · simp [h]
    · by_cases h0 : condC (2 ^ k) (3 * b) <;> simp [h0, h]
    · by_cases h0 : condC (2 ^ k) (3 * b) <;> by_cases h1 : condC (2 ^ k) (3 * b + 1) <;> simp [h0, h1, h] <;> omega
  have hsub : (Finset.range (2 ^ k / 3)).image f ⊆ (Finset.range (2 ^ k)).filter (condC (2 ^ k)) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hb
    obtain ⟨h1, h2, h3⟩ := hf b
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h3⟩
  have hinj : Set.InjOn f (Finset.range (2 ^ k / 3)) := by
    intro a _ b _ hab
    have := hf a; have := hf b; omega
  rw [← Finset.card_range (2 ^ k / 3), ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Family C. -/
def famC (e H L : ℕ) : Finset ℕ :=
  (((Finset.range e).filter (condC e)) ×ˢ ((Finset.range L).filter (fun m => excB m = false))).image
    (fun p => tet (2 * (p.1 + e)) + 6 * tet H + H * p.2)

lemma dvd_H_part (k h : ℕ) : ∃ c, 6 * tet (h * 2 ^ k) = 2 ^ k * c :=
  ⟨(h * 2 ^ k + 1) * h * (h * 2 ^ k - 1), by rw [six_mul_tet]; ring⟩

lemma famC_card (k h L : ℕ) (hh : 0 < h) :
    (famC (2 ^ k) (h * 2 ^ k) L).card =
      ((Finset.range (2 ^ k)).filter (condC (2 ^ k))).card * (L - cntE L) := by
  unfold famC
  rw [Finset.card_image_of_injOn, Finset.card_product]
  · have := good_card L; congr 1; omega
  · rintro ⟨t, m⟩ ht ⟨t', m'⟩ ht' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ht'
    simp only at he
    obtain ⟨c1, hc1⟩ := dvd_H_part k h
    have he' : tet (2 * (t + 2 ^ k)) + 2 ^ k * (c1 + h * m) = tet (2 * (t' + 2 ^ k)) + 2 ^ k * (c1 + h * m') := by
      rw [← hc1] at *; nlinarith [he]
    have hmod : tet (2 * t) % 2 ^ k = tet (2 * t') % 2 ^ k := by
      have := congrArg (· % 2 ^ k) he'
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [tet_shift_mod, tet_shift_mod] at this
    have htt := tet_two_mod_inj k t t' hmod
    rw [Nat.mod_eq_of_lt ht.1.1, Nat.mod_eq_of_lt ht'.1.1] at htt
    subst htt
    have : h * 2 ^ k * m = h * 2 ^ k * m' := by omega
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h * 2 ^ k) this
    simp [this]

lemma famC_seven (e H L : ℕ) (hL : L ≤ H ^ 2) : ∀ n ∈ famC e H L, SumOfAtMost 3 7 n := by
  intro n hn
  simp only [famC, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hn
  obtain ⟨⟨t, m⟩, ⟨_, hm, hP⟩, rfl⟩ := hn
  have h6 := six_of_divisor (6 * tet H + H * m) H m (by omega) (notExc_of_excB m hP) rfl
  have := seven_of_six_add _ (2 * (t + e)) h6
  rwa [show tet (2 * (t + e)) + (6 * tet H + H * m) = tet (2 * (t + e)) + 6 * tet H + H * m by ring] at this

lemma famC_range (e H L : ℕ) :
    ∀ n ∈ famC e H L, (H : ℤ) ^ 3 - H ≤ n ∧ 3 * (n : ℤ) < 4 * (2 * (e : ℤ)) ^ 3 + 3 * ((H : ℤ) ^ 3 - H + H * L) := by
  intro n hn
  simp only [famC, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hn
  obtain ⟨⟨t, m⟩, ⟨⟨ht, _⟩, hm, _⟩, rfl⟩ := hn
  have h6 := six_mul_tet_int H
  have hlz : (3 * tet (2 * (t + e)) : ℤ) < 4 * ((2 * e : ℕ) : ℤ) ^ 3 := by exact_mod_cast tet_two_lt (t + e) (2 * e) (by omega)
  have hm2z : (m : ℤ) < L := by exact_mod_cast hm
  have hH : (0 : ℤ) ≤ H := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  push_cast at hlz ⊢
  constructor
  · nlinarith [Nat.zero_le (tet (2 * (t + e)))]
  · nlinarith

/-- B and C are disjoint: a common element forces the same `t`, then reduction mod 3 fails. -/
lemma disjoint_BC (k L L' : ℕ) : Disjoint (fam3 (2 ^ k) (3 * 2 ^ k) L) (famC (2 ^ k) (3 * 2 ^ k) L') := by
  rw [Finset.disjoint_left]
  intro n hB hC
  simp only [fam3, famC, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hB hC
  obtain ⟨⟨t', m'⟩, ⟨ht', _, _⟩, hn'⟩ := hB
  obtain ⟨⟨t, m⟩, ⟨⟨ht, hcond⟩, _, _⟩, hn⟩ := hC
  simp only at hn hn'
  obtain ⟨c1, hc1⟩ := dvd_H_part k 3
  have hmod : tet (2 * t') % 2 ^ k = tet (2 * t) % 2 ^ k := by
    have e1 := congrArg (· % 2 ^ k) hn'; have e2 := congrArg (· % 2 ^ k) hn
    rw [show tet (2 * t') + 6 * tet (3 * 2 ^ k) + 3 * 2 ^ k * m' = tet (2 * t') + 2 ^ k * (c1 + 3 * m') by
      rw [hc1]; ring, Nat.add_mul_mod_self_left] at e1
    rw [show tet (2 * (t + 2 ^ k)) + 6 * tet (3 * 2 ^ k) + 3 * 2 ^ k * m = tet (2 * (t + 2 ^ k)) + 2 ^ k * (c1 + 3 * m)
      by rw [hc1]; ring, Nat.add_mul_mod_self_left, tet_shift_mod] at e2
    omega
  have htt := tet_two_mod_inj k t' t hmod
  rw [Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt ht] at htt
  subst htt
  apply hcond
  have e : (tet (2 * (t' + 2 ^ k)) : ℤ) - tet (2 * t') = 3 * (2 ^ k * m' - 2 ^ k * m) := by
    have := congrArg (fun z : ℕ => (z : ℤ)) (hn'.trans hn.symm); push_cast at this; linarith
  rw [e]; simp

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Uniform band density 32/105 ≈ 30.48% (kernel-checked).**  For every `j ≥ 1`, with `D = 2^j`, `g = 4D`, at least
`6400 D³ + ⌊1280 D³/3⌋ ≥ (32/105)·350 g³` integers of `[50g³, 400g³)` are sums of at most seven tetrahedral numbers. -/
theorem band_density4 (j : ℕ) (hj : 1 ≤ j) :
    6400 * (2 ^ j) ^ 3 + 1280 * (2 ^ j) ^ 3 / 3 ≤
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
  have LA : 4 ^ (j + 3 + 1) = 256 * D ^ 2 := by
    rw [hDdef, show j + 3 + 1 = j + 4 by ring, pow_add, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
      ← pow_mul]; ring_nf
  have LB : 7 * 4 ^ (j + 2 + 1) = 448 * D ^ 2 := by
    rw [hDdef, show j + 2 + 1 = j + 3 by ring, pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    ring_nf
  set FA := fam3 (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) (256 * D ^ 2)
  set FB := fam3 (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (448 * D ^ 2)
  set FC := famC (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (256 * D ^ 2)
  have cA := fam3_card (j + 4) 1 (256 * D ^ 2) (by norm_num)
  have cB := fam3_card (j + 3) 3 (448 * D ^ 2) (by norm_num)
  have cC := famC_card (j + 3) 3 (256 * D ^ 2) (by norm_num)
  have kA := cntE_pow4 (j + 3); rw [LA] at kA
  have kB := cntE_seven (j + 2); rw [LB] at kB
  have kT := condC_card (j + 3); rw [eB] at kT
  have sA := fam3_seven (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) (256 * D ^ 2) (by rw [eA]; nlinarith)
  have sB := fam3_seven (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (448 * D ^ 2) (by rw [eB]; nlinarith)
  have sC := famC_seven (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (256 * D ^ 2) (by rw [eB]; nlinarith)
  have rA := fam3_range (2 ^ (j + 4)) (1 * 2 ^ (j + 4)) (256 * D ^ 2)
  have rB := fam3_range (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (448 * D ^ 2)
  have rC := famC_range (2 ^ (j + 3)) (3 * 2 ^ (j + 3)) (256 * D ^ 2)
  have hEA : (2 : ℤ) ^ (j + 4) = 16 * (D : ℤ) := by exact_mod_cast eA
  have hEB : (2 : ℤ) ^ (j + 3) = 8 * (D : ℤ) := by exact_mod_cast eB
  push_cast at rA rB rC
  simp only [hEA, hEB] at rA rB rC
  have sub : ∀ F : Finset ℕ, (∀ n ∈ F, SumOfAtMost 3 7 n) → (∀ n ∈ F, (3200 * D ^ 3 : ℤ) ≤ n) →
      (∀ n ∈ F, 3 * (n : ℤ) < 3 * (25600 * D ^ 3)) →
      F ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro F hs hl hu n hn
    have a1 := hl n hn; have a2 := hu n hn
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by exact_mod_cast a1, ?_⟩, hs n hn⟩
    have : (n : ℤ) < 25600 * D ^ 3 := by omega
    exact_mod_cast this
  have U : FA ∪ FB ∪ FC ⊆ (Finset.Ico (3200 * D ^ 3) (25600 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact sub _ sA (fun n hn => by have := (rA n hn).1; nlinarith) (fun n hn => by have := (rA n hn).2; nlinarith)
    · exact sub _ sB (fun n hn => by have := (rB n hn).1; nlinarith) (fun n hn => by have := (rB n hn).2; nlinarith)
    · exact sub _ sC (fun n hn => by have := (rC n hn).1; nlinarith) (fun n hn => by have := (rC n hn).2; nlinarith)
  have dAB : Disjoint FA FB := disjoint_of_bounds _ _ (40960 * (D : ℤ) ^ 3) (13824 * (D : ℤ) ^ 3 - 24 * D)
    (fun n hn => by have := (rA n hn).2; nlinarith) (fun n hn => by have := (rB n hn).1; nlinarith) (by nlinarith)
  have dAC : Disjoint FA FC := disjoint_of_bounds _ _ (40960 * (D : ℤ) ^ 3) (13824 * (D : ℤ) ^ 3 - 24 * D)
    (fun n hn => by have := (rA n hn).2; nlinarith) (fun n hn => by have := (rC n hn).1; nlinarith) (by nlinarith)
  have dBC : Disjoint FB FC := disjoint_BC (j + 3) (448 * D ^ 2) (256 * D ^ 2)
  have dABC : Disjoint (FA ∪ FB) FC := Finset.disjoint_union_left.mpr ⟨dAC, dBC⟩
  have hc := Finset.card_le_card U
  rw [Finset.card_union_of_disjoint dABC, Finset.card_union_of_disjoint dAB, cA, cB, cC, eA, eB] at hc
  have hA' : 1280 * D ^ 2 ≤ 6 * (256 * D ^ 2 - cntE (256 * D ^ 2)) := by omega
  have hB' : 2240 * D ^ 2 ≤ 6 * (448 * D ^ 2 - cntE (448 * D ^ 2)) := by omega
  have ha : 256 * D ^ 2 - cntE (256 * D ^ 2) ≤ 256 * D ^ 2 := Nat.sub_le _ _
  generalize 256 * D ^ 2 - cntE (256 * D ^ 2) = a at hA' hc ha
  generalize 448 * D ^ 2 - cntE (448 * D ^ 2) = b at hB' hc
  generalize ((Finset.range (8 * D)).filter (condC (8 * D))).card = T at kT hc
  have hT3 : 8 * D ≤ 3 * T + 2 := by omega
  have p1 : 8 * D * (1280 * D ^ 2) ≤ (3 * T + 2) * (6 * a) := Nat.mul_le_mul hT3 hA'
  have p2 : 16 * D * (1280 * D ^ 2) ≤ 16 * D * (6 * a) := Nat.mul_le_mul_left _ hA'
  have p3 : 8 * D * (2240 * D ^ 2) ≤ 8 * D * (6 * b) := Nat.mul_le_mul_left _ hB'
  have p5 : 2 * D ^ 2 ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hD2
  have e3 : D ^ 3 = D * D ^ 2 := by ring
  clear_value FA FB FC
  clear U sub rA rB rC sA sB sC cA cB cC kA kB dAB dAC dBC dABC
  have hC3 : 1280 * D ^ 3 ≤ 3 * (T * a) := by rw [e3]; nlinarith [p1, p5, ha]
  have hAB : 6400 * D ^ 3 ≤ 16 * D * a + 8 * D * b := by rw [e3]; nlinarith [p2, p3]
  have hdiv : 1280 * D ^ 3 / 3 ≤ T * a := Nat.div_le_of_le_mul (by linarith)
  generalize 1280 * D ^ 3 / 3 = q at hdiv ⊢
  generalize 16 * D * a + 8 * D * b = u at hAB hc
  generalize T * a = v at hdiv hc
  omega

end Tetrahedral
