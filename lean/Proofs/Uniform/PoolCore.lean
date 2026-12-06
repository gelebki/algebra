import Proofs.Uniform.SixScaleClass
import Proofs.Uniform.DyadicSelect
import Proofs.Uniform.StripCount5

/-!
# The prime-pool core lemma

`B` with `8 ∣ B`, `E = 2^e` with `8 ∣ E`, `D = BE`, `189D³ ≤ n`, `n + 5D ≤ 207D³`, `v < E`, `E ∣ n − Q(2v)`,
`S = (n − Q(2v))/E`.  `k_j = 2(v + jE)` (`j < 3B`, `k_j < 6D`), `C_j = (Q(k_j) − Q(2v))/E`,
`3C_j = 12jv² + 12j²Ev + 4j³E² − j`.  For a prime `p ∈ [19B/4, 21B/4]`, `H = pE`:
if `S − C_j = p·w` and `(w + 1) mod 8 ∈ {1,2,3,5,6}` then `m = w − H² + 1 ∈ [0, H²]` and
`n = Q(k_j) + H³ − H + Hm` is a sum of seven tetrahedral numbers (`pool_witness`).
For a fixed row (`v`, `S mod 8`): exactly `15B/8` good indices (`good_count`), each value of `C_j mod p`
has at most three good preimages (`fiber_le_three`, a cubic over `ZMod p`), hence a set `R` of exactly `5B/8`
residues mod `p` certifying seven (`pool_row`).
-/

namespace Tetrahedral

open Simplex Finset Polynomial

def Cj (v E j : ℕ) : ℕ := (tet (2 * (v + j * E)) - tet (2 * v)) / E

lemma tet_two_mono (a b : ℕ) (h : a ≤ b) : tet (2 * a) ≤ tet (2 * b) := by
  unfold tet; exact Nat.choose_le_choose 3 (by omega)

lemma Cj_spec (v E e j : ℕ) (hE : E = 2 ^ e) :
    E * Cj v E j = tet (2 * (v + j * E)) - tet (2 * v) ∧
    (3 * Cj v E j : ℤ) = 12 * j * v ^ 2 + 12 * j ^ 2 * E * v + 4 * j ^ 3 * E ^ 2 - j := by
  have hE0 : 0 < E := by rw [hE]; positivity
  have hmono := tet_two_mono v (v + j * E) (by omega)
  have h := tet_two_shift v E j
  have h3 : (E : ℤ) ∣ 3 * ((tet (2 * (v + j * E)) : ℤ) - tet (2 * v)) :=
    ⟨(j : ℤ) * (12 * (v : ℤ) ^ 2 + 12 * j * E * v + 4 * (j : ℤ) ^ 2 * (E : ℤ) ^ 2 - 1), by rw [h]; ring⟩
  have hc : IsCoprime (E : ℤ) 3 := by rw [hE]; push_cast; exact IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
  obtain ⟨c, hcz⟩ := hc.dvd_of_dvd_mul_left h3
  have hc0 : 0 ≤ c := by
    have hm' : (tet (2 * v) : ℤ) ≤ tet (2 * (v + j * E)) := by exact_mod_cast hmono
    have hsub : (0 : ℤ) ≤ (tet (2 * (v + j * E)) : ℤ) - tet (2 * v) := by linarith
    rw [hcz] at hsub
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hE0)).mp hsub
  have hdvd : E ∣ tet (2 * (v + j * E)) - tet (2 * v) := by
    refine ⟨c.toNat, ?_⟩
    have : ((tet (2 * (v + j * E)) - tet (2 * v) : ℕ) : ℤ) = E * c := by push_cast [hmono]; exact hcz
    have e2 : ((E * c.toNat : ℕ) : ℤ) = E * c := by push_cast; rw [Int.toNat_of_nonneg hc0]
    exact_mod_cast this.trans e2.symm
  have hmul : E * Cj v E j = tet (2 * (v + j * E)) - tet (2 * v) := by
    unfold Cj; exact Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_⟩
  have hz : (E : ℤ) * Cj v E j = (tet (2 * (v + j * E)) : ℤ) - tet (2 * v) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hmul; push_cast [hmono] at this; exact this
  have : (E : ℤ) * (3 * Cj v E j) = (E : ℤ) * (12 * j * v ^ 2 + 12 * j ^ 2 * E * v + 4 * j ^ 3 * E ^ 2 - j) := by
    linear_combination 3 * hz + h
  exact mul_left_cancel₀ (by exact_mod_cast hE0.ne') this

def safe8 (x : ℕ) : Bool := x == 1 || x == 2 || x == 3 || x == 5 || x == 6

lemma safe8_notExc (m : ℕ) (h : safe8 (m % 8) = true) : NotExc m := by
  apply notExc_of_mod8_set
  simp only [safe8, Bool.or_eq_true, beq_iff_eq] at h; omega

/-- **Witness.** -/
theorem pool_witness (B E e p v j n : ℕ) (w : ℤ) (hE : E = 2 ^ e) (hE8 : 8 ∣ E) (hp1 : 19 * B ≤ 4 * p)
    (hp2 : 4 * p ≤ 21 * B) (hp0 : 0 < p) (hv : v < E) (hj : j < 3 * B) (hlo : 189 * (B * E) ^ 3 ≤ n)
    (hhi : n + 5 * (B * E) ≤ 207 * (B * E) ^ 3) (hQ : tet (2 * v) ≤ n) (hdiv : E ∣ n - tet (2 * v))
    (hw : ((n - tet (2 * v)) / E : ℕ) - (Cj v E j : ℤ) = p * w) (hsafe : ∀ x : ℕ, ((x : ℤ) : ZMod 8) = ((w + 1 : ℤ) : ZMod 8) → safe8 (x % 8) = true) :
    SumOfAtMost 3 7 n := by
  have hE0 : 0 < E := by rw [hE]; positivity
  set D := B * E with hD
  set S := (n - tet (2 * v)) / E with hS
  set H := p * E with hH
  obtain ⟨hCmul, _⟩ := Cj_spec v E e j hE
  have hES : E * S = n - tet (2 * v) := Nat.mul_div_cancel' hdiv
  have hkD : v + j * E < 3 * D := by rw [hD]; nlinarith
  have hQk := tet_two_lt (v + j * E) (3 * D) hkD
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hp1 hp2; omega
    · exact Nat.mul_pos h hE0
  -- n − Q(k_j) = H·w over ℤ
  have hmono := tet_two_mono v (v + j * E) (by omega)
  set R : ℤ := (n : ℤ) - tet (2 * (v + j * E)) with hR
  have hRw : R = H * w := by
    have a1 : (E : ℤ) * S = n - tet (2 * v) := by have := congrArg (Nat.cast : ℕ → ℤ) hES; push_cast [hQ] at this; exact this
    have a2 : (E : ℤ) * Cj v E j = tet (2 * (v + j * E)) - tet (2 * v) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hCmul; push_cast [hmono] at this; exact this
    rw [hR, hH]; push_cast; linear_combination -a1 + a2 + (E : ℤ) * hw
  -- window
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD0
  have hHz : (H : ℤ) = p * E := by rw [hH]; push_cast; ring
  have c1 : (19 * (D : ℤ)) ^ 3 ≤ (4 * (H : ℤ)) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    have : (19 * B : ℤ) ≤ 4 * p := by exact_mod_cast hp1
    rw [hHz, hD]; push_cast; nlinarith [hE0]
  have c2 : (4 * (H : ℤ)) ^ 3 ≤ (21 * (D : ℤ)) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    have : (4 * p : ℤ) ≤ 21 * B := by exact_mod_cast hp2
    rw [hHz, hD]; push_cast; nlinarith [hE0]
  have h4H : 4 * (H : ℤ) ≤ 21 * D := by
    have : (4 * p : ℤ) ≤ 21 * B := by exact_mod_cast hp2
    rw [hHz, hD]; push_cast; nlinarith [hE0]
  have hH0 : (0 : ℤ) < H := by rw [hHz]; positivity
  have hloz : (189 : ℤ) * D ^ 3 ≤ n := by exact_mod_cast hlo
  have hhiz : (n : ℤ) + 5 * D ≤ 207 * D ^ 3 := by exact_mod_cast hhi
  have hQkz : 3 * (tet (2 * (v + j * E)) : ℤ) < 4 * (3 * D) ^ 3 := by exact_mod_cast hQk
  have hQ0 : (0 : ℤ) ≤ tet (2 * (v + j * E)) := by positivity
  have e1 : (4 * (H : ℤ)) ^ 3 = 64 * (H : ℤ) ^ 3 := by ring
  have e2 : (21 * (D : ℤ)) ^ 3 = 9261 * (D : ℤ) ^ 3 := by ring
  have e3 : (19 * (D : ℤ)) ^ 3 = 6859 * (D : ℤ) ^ 3 := by ring
  have e4 : (4 * (3 * (D : ℤ)) ^ 3) = 108 * (D : ℤ) ^ 3 := by ring
  push_cast at hQkz
  rw [e4] at hQkz
  rw [e1, e2] at c2
  rw [e1, e3] at c1
  have hDD : (D : ℤ) ≤ (D : ℤ) ^ 3 := by
    have : D ^ 1 ≤ D ^ 3 := Nat.pow_le_pow_right hD0 (by norm_num)
    rw [pow_one] at this; exact_mod_cast this
  have hwin : (H : ℤ) ^ 3 - H ≤ R ∧ R ≤ 2 * (H : ℤ) ^ 3 - H := by
    rw [hR]
    generalize ((tet (2 * (v + j * E)) : ℕ) : ℤ) = Qk at hQkz hQ0 ⊢
    generalize (n : ℤ) = nz at hloz hhiz ⊢
    generalize (H : ℤ) = Hz at c1 c2 h4H hH0 ⊢
    generalize (D : ℤ) = Dz at c1 c2 h4H hloz hhiz hQkz hDD hDz ⊢
    constructor
    · linarith only [hloz, hQkz, c2, hH0, hDD, hDz]
    · linarith only [hhiz, hQ0, c1, h4H, hDD, hDz]
  obtain ⟨hRlo, hRhi⟩ := hwin
  have hwlo : (H : ℤ) ^ 2 - 1 ≤ w := by
    have : (H : ℤ) * ((H : ℤ) ^ 2 - 1) ≤ H * w := by
      rw [← hRw, show (H : ℤ) * ((H : ℤ) ^ 2 - 1) = (H : ℤ) ^ 3 - H by ring]; exact hRlo
    exact le_of_mul_le_mul_left this hH0
  have hwhi : w ≤ 2 * (H : ℤ) ^ 2 - 1 := by
    have : (H : ℤ) * w ≤ H * (2 * (H : ℤ) ^ 2 - 1) := by
      rw [← hRw, show (H : ℤ) * (2 * (H : ℤ) ^ 2 - 1) = 2 * (H : ℤ) ^ 3 - H by ring]; exact hRhi
    exact le_of_mul_le_mul_left this hH0
  -- m
  set mz : ℤ := w - (H : ℤ) ^ 2 + 1 with hmz
  have hm0 : 0 ≤ mz := by rw [hmz]; linarith only [hwlo]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = mz := ⟨mz.toNat, Int.toNat_of_nonneg hm0⟩
  have hH8 : (8 : ℤ) ∣ (H : ℤ) ^ 2 := by
    obtain ⟨f, hf⟩ := hE8; rw [hHz, hf]; push_cast; exact ⟨8 * p ^ 2 * f ^ 2, by ring⟩
  have hm8 : safe8 (m % 8) = true := by
    apply hsafe
    rw [hm, hmz]; obtain ⟨c, hc⟩ := hH8; rw [hc]; push_cast
    rw [show (8 : ZMod 8) = 0 by decide]; ring
  have hmH : m ≤ H ^ 2 := by
    have : (m : ℤ) ≤ (H : ℤ) ^ 2 := by rw [hm, hmz]; linarith only [hwhi]
    exact_mod_cast this
  have hHH : (H : ℤ) ≤ (H : ℤ) ^ 3 := by
    have h1 : 1 ≤ H := by have := hH0; omega
    have : H ^ 1 ≤ H ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
    rw [pow_one] at this; exact_mod_cast this
  have hR0 : 0 ≤ R := by linarith only [hRlo, hHH]
  have hle : tet (2 * (v + j * E)) ≤ n := by
    have : (tet (2 * (v + j * E)) : ℤ) ≤ n := by rw [hR] at hR0; linarith only [hR0]
    exact_mod_cast this
  have hsix : SumOfAtMost 3 6 (n - tet (2 * (v + j * E))) := by
    refine six_of_divisor _ H m hmH (safe8_notExc m hm8) ?_
    have h6 := six_mul_tet_int H
    have : ((n - tet (2 * (v + j * E)) : ℕ) : ℤ) = 6 * tet H + H * m := by
      push_cast [hle]; rw [hm, hmz, h6]; linear_combination hRw
    exact_mod_cast this
  have := seven_of_six_add _ (2 * (v + j * E)) hsix
  rwa [show tet (2 * (v + j * E)) + (n - tet (2 * (v + j * E))) = n by omega] at this


def cm8 (v j : ℕ) : ℕ := (3 * j * (12 * (v % 2) + 7)) % 8

lemma zmod8_sq4 (v : ℕ) : 4 * ((v : ℤ) : ZMod 8) ^ 2 = 4 * ((v % 2 : ℕ) : ZMod 8) := by
  rcases Nat.even_or_odd v with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have : (a + a) % 2 = 0 := by omega
    rw [this]; push_cast; ring_nf; rw [show (16 : ZMod 8) = 0 by decide]; ring
  · have : (2 * a + 1) % 2 = 1 := by omega
    rw [this]; push_cast; ring_nf; rw [show (16 : ZMod 8) = 0 by decide]; ring

lemma Cj_zmod8 (v E e j : ℕ) (hE : E = 2 ^ e) (hE8 : 8 ∣ E) :
    ((Cj v E j : ℤ) : ZMod 8) = ((cm8 v j : ℕ) : ZMod 8) := by
  obtain ⟨_, h3⟩ := Cj_spec v E e j hE
  have c := congrArg (Int.cast : ℤ → ZMod 8) h3
  obtain ⟨f, hf⟩ := hE8
  push_cast at c
  have hEz : (E : ZMod 8) = 0 := by rw [hf]; push_cast; rw [show (8 : ZMod 8) = 0 by decide, zero_mul]
  rw [hEz] at c
  unfold cm8; rw [ZMod.natCast_mod]; push_cast
  have hv := zmod8_sq4 v; push_cast at hv
  have h8 : (8 : ZMod 8) = 0 := by decide
  linear_combination 3 * c + 9 * (j : ZMod 8) * hv + (-((Cj v E j : ℕ) : ZMod 8) - 3 * (j : ZMod 8)) * h8

def goodJ (p v s j : ℕ) : Bool := safe8 (((p % 8) * (s + 8 - cm8 v j) + 1) % 8)

lemma goodJ_table : ∀ p8 < 8, p8 % 2 = 1 → ∀ s < 8, ∀ v2 < 2,
    ((range 8).filter (fun j => safe8 ((p8 * (s + 8 - (3 * j * (12 * v2 + 7)) % 8) + 1) % 8) = true)).card = 5 := by
  decide +kernel

lemma goodJ_period (p v s j : ℕ) : goodJ p v s (j + 8) = goodJ p v s j := by
  unfold goodJ cm8
  congr 3
  rw [show 3 * (j + 8) * (12 * (v % 2) + 7) = 3 * j * (12 * (v % 2) + 7) + 8 * (3 * (12 * (v % 2) + 7)) by ring,
    Nat.add_mul_mod_self_left]

lemma good_count (B p v s : ℕ) (hB : 8 ∣ B) (hp : p % 2 = 1) (hs : s < 8) :
    ((range (3 * B)).filter (fun j => goodJ p v s j = true)).card = 15 * B / 8 := by
  obtain ⟨b, rfl⟩ := hB
  rw [Finset.card_filter]
  have h := sum_block_periodic 8 (fun j => if goodJ p v s j = true then 1 else 0)
    (fun x => by simp only [goodJ_period]) 0 (3 * b)
  simp only [zero_add] at h
  rw [show 3 * (8 * b) = 8 * (3 * b) by ring, h]
  have h8 : ∑ i ∈ range 8, (if goodJ p v s i = true then 1 else 0) = 5 := by
    rw [← Finset.card_filter]
    have := goodJ_table (p % 8) (Nat.mod_lt _ (by norm_num)) (by omega) s hs (v % 2) (Nat.mod_lt _ (by norm_num))
    unfold goodJ cm8; exact this
  rw [h8]; omega

/-- At most three indices `j < 3B` per value of `C_j mod p` (a cubic over `ZMod p`). -/
lemma fiber_le_three (B E e p v c : ℕ) (hE : E = 2 ^ e) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hBp : 3 * B ≤ p) (G : Finset ℕ) (hG : G ⊆ range (3 * B)) :
    (G.filter (fun j => Cj v E j % p = c)).card ≤ 3 := by
  haveI := Fact.mk hp
  set a : ZMod p := 4 * (E : ZMod p) ^ 2
  have ha : a ≠ 0 := by
    intro h0
    have : ((4 * E ^ 2 : ℕ) : ZMod p) = 0 := by push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff] at this
    rw [hE, show 4 * (2 ^ e) ^ 2 = 2 ^ (2 * e + 2) by ring] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))
  set P : (ZMod p)[X] := C a * X ^ 3 + C (12 * (E : ZMod p) * v) * X ^ 2 + C (12 * (v : ZMod p) ^ 2 - 1) * X +
    C (-(3 * (c : ZMod p))) with hP
  have hdeg : P.natDegree = 3 := natDegree_cubic ha
  have hP0 : P ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  have hroot : ∀ j ∈ G.filter (fun j => Cj v E j % p = c), ((j : ℕ) : ZMod p) ∈ P.roots.toFinset := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    obtain ⟨_, h3⟩ := Cj_spec v E e j hE
    have c3 := congrArg (Int.cast : ℤ → ZMod p) h3
    push_cast at c3
    have hc : ((Cj v E j : ℕ) : ZMod p) = (c : ZMod p) := by
      rw [← hj.2, ZMod.natCast_mod]
    rw [hc] at c3
    linear_combination -c3
  calc (G.filter (fun j => Cj v E j % p = c)).card
      = ((G.filter (fun j => Cj v E j % p = c)).image (fun j : ℕ => (j : ZMod p))).card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        have hx' := Finset.mem_range.mp (hG hx.1); have hy' := Finset.mem_range.mp (hG hy.1)
        have := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    _ ≤ P.roots.toFinset.card := Finset.card_le_card (fun z hz => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact hroot j hj)
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = 3 := hdeg

/-- **Row lemma.** For a fixed row (`v`, `S mod 8 = s`) and prime `p ∈ [19B/4, 21B/4]` there are exactly
`5B/8` residues mod `p` such that `S mod p` in them certifies seven terms. -/
theorem pool_row (B E e p v s : ℕ) (hB : 8 ∣ B) (hE : E = 2 ^ e) (hE8 : 8 ∣ E) (hp : p.Prime) (hp2 : p ≠ 2)
    (h1 : 19 * B ≤ 4 * p) (h2 : 4 * p ≤ 21 * B) (hv : v < E) (hs : s < 8) :
    ∃ R : Finset ℕ, R ⊆ range p ∧ R.card = 5 * B / 8 ∧ ∀ n, 189 * (B * E) ^ 3 ≤ n → n + 5 * (B * E) ≤ 207 * (B * E) ^ 3 →
      tet (2 * v) ≤ n → E ∣ n - tet (2 * v) → (n - tet (2 * v)) / E % 8 = s →
      (n - tet (2 * v)) / E % p ∈ R → SumOfAtMost 3 7 n := by
  have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; have := hp.two_le; omega
    · exact h
  have hp3 : p ≠ 3 := by
    rintro rfl; obtain ⟨b, hb⟩ := hB; omega
  have hBp : 3 * B ≤ p := by omega
  set G := (range (3 * B)).filter (fun j => goodJ p v s j = true)
  have hGc : G.card = 15 * B / 8 := good_count B p v s hB hpodd hs
  have hR0 : 5 * B / 8 ≤ (G.image (fun j => Cj v E j % p)).card := by
    have := Finset.card_le_mul_card_image G 3 (fun c _ => fiber_le_three B E e p v c hE hp hp2 hp3 hBp G
      (Finset.filter_subset _ _))
    rw [hGc] at this
    obtain ⟨b, rfl⟩ := hB
    omega
  obtain ⟨R, hRsub, hRc⟩ := Finset.exists_subset_card_eq hR0
  refine ⟨R, fun x hx => ?_, hRc, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hRsub hx); exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  intro n hlo hhi hQ hdiv hS8 hSp
  obtain ⟨j, hjG, hjc⟩ := Finset.mem_image.mp (hRsub hSp)
  rw [Finset.mem_filter, Finset.mem_range] at hjG
  set S := (n - tet (2 * v)) / E with hSdef
  have hpd : (p : ℤ) ∣ (S : ℤ) - Cj v E j := by
    have hm : (Cj v E j : ℤ) ≡ (S : ℤ) [ZMOD p] := by
      unfold Int.ModEq; have := congrArg (Nat.cast : ℕ → ℤ) hjc; push_cast at this; exact this
    exact hm.dvd
  obtain ⟨w, hw⟩ := hpd
  refine pool_witness B E e p v j n w hE hE8 h1 h2 hp.pos hv hjG.1 hlo hhi hQ hdiv hw ?_
  intro x hx
  have hg := hjG.2
  unfold goodJ at hg
  have hp8sq : ((p : ℤ) : ZMod 8) ^ 2 = 1 := by
    have e1 : ((p : ℤ) : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by push_cast; rw [ZMod.natCast_mod]
    rw [e1]
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hwz : ((w : ℤ) : ZMod 8) = (p : ZMod 8) * ((S : ZMod 8) - (Cj v E j : ZMod 8)) := by
    have c := congrArg (Int.cast : ℤ → ZMod 8) hw; push_cast at c hp8sq
    rw [c]; linear_combination (-(w : ZMod 8)) * hp8sq
  have hC8 := Cj_zmod8 v E e j hE hE8
  have hS8' : ((S : ℤ) : ZMod 8) = ((s : ℕ) : ZMod 8) := by push_cast; rw [← hS8, ZMod.natCast_mod]
  have hcm : cm8 v j < 8 := Nat.mod_lt _ (by norm_num)
  have key : ((x : ℕ) : ZMod 8) = (((p % 8) * (s + 8 - cm8 v j) + 1) % 8 : ℕ) := by
    have hx' : ((x : ℤ) : ZMod 8) = ((w + 1 : ℤ) : ZMod 8) := hx
    push_cast at hx' hC8 hS8' ⊢
    rw [ZMod.natCast_mod, hx', hwz, hC8, hS8']
    push_cast [show cm8 v j ≤ s + 8 by omega, ZMod.natCast_mod]
    rw [show (8 : ZMod 8) = 0 by decide]; ring
  have := (ZMod.natCast_eq_natCast_iff' x _ 8).mp key
  rw [Nat.mod_mod] at this
  rw [this]; exact hg

end Tetrahedral

#print axioms Tetrahedral.pool_witness
#print axioms Tetrahedral.pool_row
