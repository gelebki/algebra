import Proofs.Uniform.SixScaleClass122
import Proofs.Uniform.StripCount5
import Proofs.Uniform.BandCount3
import Proofs.Uniform.DyadicSelect

/-!
# A finite lower count for original `n` at dyadic `D`, three seventh indices

`D = 2^i`, interval `I = [189D³, 207D³ − 5D]`.  For `u < D`, `j < 3`, `k_j = 2(u + jD)` and `m`:
`n(u,j,m) = Q(k_j) + D·(3m + 153D² − 5)`, so `s = 3m + 153D² − 5 ≡ 1 (mod 3)`, `m = (s+5)/3 − 51D²`.
`J(u)` keeps one `j` per residue of `Q(k_j) mod 3`.  Distinct parameters give distinct `n`: `n ≡ Q(2u) (mod D)` fixes
`u` (dyadic selector), `n ≡ Q(k_j) + D (mod 3)` fixes `j ∈ J(u)`.  Acceptance `accC m` (period 6144):
`m ≡ 2 (mod 24)`, or `m ≡ 3 (mod 8)`, or `m = 4^e m'` with `m' mod 8 ∈ {1,2,3,5,6}`, `e = 1..4`
(each implies the `six_class122` hypotheses).
-/

namespace Tetrahedral

open Simplex Finset

def accC (m : ℕ) : Bool :=
  m % 24 == 2 || m % 8 == 3 ||
    (m % 4 == 0 && ((m / 4) % 8 == 1 || (m / 4) % 8 == 2 || (m / 4) % 8 == 3 || (m / 4) % 8 == 5 || (m / 4) % 8 == 6)) ||
    (m % 16 == 0 && ((m / 16) % 8 == 1 || (m / 16) % 8 == 2 || (m / 16) % 8 == 3 || (m / 16) % 8 == 5 || (m / 16) % 8 == 6)) ||
    (m % 64 == 0 && ((m / 64) % 8 == 1 || (m / 64) % 8 == 2 || (m / 64) % 8 == 3 || (m / 64) % 8 == 5 || (m / 64) % 8 == 6)) ||
    (m % 256 == 0 && ((m / 256) % 8 == 1 || (m / 256) % 8 == 2 || (m / 256) % 8 == 3 || (m / 256) % 8 == 5 ||
      (m / 256) % 8 == 6))

lemma excB_pow4_mul (e x : ℕ) : excB (4 ^ e * x) = excB x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, mul_comm (4 ^ e) 4, mul_assoc, excB_four_mul, ih]

lemma notExc_level (m e : ℕ) (hd : 4 ^ e ∣ m) (h : (m / 4 ^ e) % 8 = 1 ∨ (m / 4 ^ e) % 8 = 2 ∨ (m / 4 ^ e) % 8 = 3 ∨
    (m / 4 ^ e) % 8 = 5 ∨ (m / 4 ^ e) % 8 = 6) : NotExc m := by
  obtain ⟨x, rfl⟩ := hd
  have hp : 0 < 4 ^ e := by positivity
  rw [Nat.mul_div_cancel_left _ hp] at h
  apply notExc_of_excB
  rw [excB_pow4_mul, excB_not_four _ (by omega)]
  simp; omega

lemma accC_sound (m : ℕ) (h : accC m = true) :
    m % 24 = 2 ∨ ((m % 4 = 0 ∨ m % 4 = 3) ∧ NotExc m) := by
  simp only [accC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((h | h) | ⟨h4, h'⟩) | ⟨h4, h'⟩) | ⟨h4, h'⟩) | ⟨h4, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, notExc_level m 0 (by simp) (by simp; omega)⟩
  · exact Or.inr ⟨by omega, notExc_level m 1 (by norm_num; omega) (by norm_num; omega)⟩
  · exact Or.inr ⟨by omega, notExc_level m 2 (by norm_num; omega) (by norm_num; omega)⟩
  · exact Or.inr ⟨by omega, notExc_level m 3 (by norm_num; omega) (by norm_num; omega)⟩
  · exact Or.inr ⟨by omega, notExc_level m 4 (by norm_num; omega) (by norm_num; omega)⟩

lemma accC_count : ((range 6144).filter (fun m => accC m = true)).card = 2299 := by decide +kernel

lemma accC_periodic (x : ℕ) : accC (x + 6144) = accC x := by
  simp only [accC]
  have e1 : (x + 6144) % 24 = x % 24 := by omega
  have e2 : (x + 6144) % 8 = x % 8 := by omega
  have e3 : (x + 6144) % 4 = x % 4 := by omega
  have e4 : (x + 6144) / 4 % 8 = x / 4 % 8 := by omega
  have e5 : (x + 6144) % 16 = x % 16 := by omega
  have e6 : (x + 6144) / 16 % 8 = x / 16 % 8 := by omega
  have e7 : (x + 6144) % 64 = x % 64 := by omega
  have e8 : (x + 6144) / 64 % 8 = x / 64 % 8 := by omega
  have e9 : (x + 6144) % 256 = x % 256 := by omega
  have e10 : (x + 6144) / 256 % 8 = x / 256 % 8 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-- Accepted `m` in any run of `L` consecutive integers. -/
lemma accC_run (A L : ℕ) : (L / 6144) * 2299 ≤ ((Ico A (A + L)).filter (fun m => accC m = true)).card := by
  rw [card_filter_Ico_eq_sum]
  have h := sum_lb_periodic 6144 (fun m => if accC m = true then 1 else 0)
    (fun x => by simp only [accC_periodic]) A L
  rw [← accC_count, Finset.card_filter]; exact h

/-- Selected indices: one per residue of `Q(k_j) mod 3`. -/
def Jsel (u D : ℕ) : Finset ℕ :=
  (range 3).filter (fun j => ∀ j' < j, tet (2 * (u + j' * D)) % 3 ≠ tet (2 * (u + j * D)) % 3)

lemma tet_two_shift_dvd (u D j : ℕ) (i : ℕ) (hD : D = 2 ^ i) :
    tet (2 * (u + j * D)) % D = tet (2 * u) % D := by
  have h := tet_two_shift u D j
  have h3 : (D : ℤ) ∣ 3 * ((tet (2 * (u + j * D)) : ℤ) - tet (2 * u)) :=
    ⟨(j : ℤ) * (12 * (u : ℤ) ^ 2 + 12 * j * D * u + 4 * (j : ℤ) ^ 2 * (D : ℤ) ^ 2 - 1), by rw [h]; ring⟩
  have hc : IsCoprime (D : ℤ) 3 := by rw [hD]; push_cast; exact IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
  have h1 := hc.dvd_of_dvd_mul_left h3
  have hz : ((tet (2 * (u + j * D)) : ℤ) : ZMod D) = ((tet (2 * u) : ℤ) : ZMod D) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have : (tet (2 * u) : ℤ) - tet (2 * (u + j * D)) = -((tet (2 * (u + j * D)) : ℤ) - tet (2 * u)) := by ring
    rw [this]; exact (dvd_neg).mpr h1
  push_cast at hz
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz

lemma floor_facts (y c : ℕ) (hc : 0 < c) : y < c * (y / c + 1) ∧ c * (y / c + 1) ≤ y + c := by
  have h1 := Nat.div_add_mod y c
  have h2 := Nat.mod_lt y hc
  have h3 := Nat.mul_div_le y c
  rw [Nat.mul_add, mul_one]
  constructor <;> omega

/-- The old image set with its residue description (used for disjointness with later constructions). -/
theorem old_set (i : ℕ) (hi : 3 ≤ i) : ∃ S : Finset ℕ,
    S ⊆ (Icc (189 * (2 ^ i) ^ 3) (207 * (2 ^ i) ^ 3 - 5 * 2 ^ i)).filter (fun n => SumOfAtMost 3 7 n) ∧
    (∑ u ∈ range (2 ^ i), (Jsel u (2 ^ i)).card) * (((6 * (2 ^ i) ^ 2 - 2) / 6144) * 2299) ≤ S.card ∧
    ∀ n ∈ S, ∃ u < 2 ^ i, ∃ j ∈ Jsel u (2 ^ i), n % 2 ^ i = tet (2 * u) % 2 ^ i ∧
      n % 3 = (tet (2 * (u + j * 2 ^ i)) + 2 ^ i) % 3 := by
  set D := 2 ^ i with hD
  have hD8 : 8 ≤ D := by rw [hD]; calc 8 = 2 ^ 3 := by norm_num
                                    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have hD0 : 0 < D := by omega
  have hD2 : 5 ≤ 153 * D ^ 2 := by nlinarith
  have hD3 : 5 * D ≤ 153 * D ^ 3 := by nlinarith
  have h6D : 2 ≤ 6 * D ^ 2 := by nlinarith
  set L := 6 * D ^ 2 - 2 with hL
  have hLz : (L : ℤ) = 6 * (D : ℤ) ^ 2 - 2 := by rw [hL]; push_cast [h6D]; ring
  let Qj : ℕ → ℕ → ℕ := fun u j => tet (2 * (u + j * D))
  let yv : ℕ → ℕ → ℕ := fun u j => 36 * D ^ 3 + 5 * D - Qj u j
  let A : ℕ → ℕ → ℕ := fun u j => yv u j / (3 * D) + 1
  let nf : ℕ × ℕ × ℕ → ℕ := fun x => Qj x.1 x.2.1 + D * (3 * x.2.2 + 153 * D ^ 2 - 5)
  have hQlt : ∀ u j, u < D → j < 3 → Qj u j < 36 * D ^ 3 := by
    intro u j hu hj
    have := tet_two_lt (u + j * D) (3 * D) (by nlinarith)
    simp only [Qj]; nlinarith
  have hnfz : ∀ u j m, (nf (u, j, m) : ℤ) = Qj u j + 3 * (D : ℤ) * m + 153 * (D : ℤ) ^ 3 - 5 * D := by
    intro u j m; simp only [nf]; push_cast [show 5 ≤ 3 * m + 153 * D ^ 2 by omega]; ring
  have hyz : ∀ u j, u < D → j < 3 → (yv u j : ℤ) = 36 * (D : ℤ) ^ 3 + 5 * D - Qj u j := by
    intro u j hu hj; have := hQlt u j hu hj; simp only [yv]; push_cast [show Qj u j ≤ 36 * D ^ 3 + 5 * D by omega]; ring
  have hwin : ∀ u j m, u < D → j < 3 → A u j ≤ m → m < A u j + L →
      189 * D ^ 3 ≤ nf (u, j, m) ∧ nf (u, j, m) + D ≤ 207 * D ^ 3 - 5 * D := by
    intro u j m hu hj h1 h2
    obtain ⟨f1, f2⟩ := floor_facts (yv u j) (3 * D) (by omega)
    have p1 : 3 * D * A u j ≤ 3 * D * m := Nat.mul_le_mul_left _ h1
    have p2 : 3 * D * (m + 1) ≤ 3 * D * (A u j + L) := Nat.mul_le_mul_left _ h2
    have z1 : (yv u j : ℤ) < 3 * D * A u j := by exact_mod_cast f1
    have z2 : (3 * D * A u j : ℤ) ≤ yv u j + 3 * D := by exact_mod_cast f2
    have z3 : (3 * D * A u j : ℤ) ≤ 3 * D * m := by exact_mod_cast p1
    have z4 : (3 * D * (m + 1) : ℤ) ≤ 3 * D * (A u j + L) := by exact_mod_cast p2
    have hy := hyz u j hu hj
    have hn := hnfz u j m
    have e5 : (5 * D : ℕ) ≤ 207 * D ^ 3 := by nlinarith
    constructor
    · have : (189 * D ^ 3 : ℤ) ≤ nf (u, j, m) := by rw [hn]; nlinarith
      exact_mod_cast this
    · have : (nf (u, j, m) + D : ℤ) ≤ 207 * D ^ 3 - 5 * D := by rw [hn]; rw [hLz] at z4; nlinarith
      have e : ((207 * D ^ 3 - 5 * D : ℕ) : ℤ) = 207 * (D : ℤ) ^ 3 - 5 * D := by push_cast [e5]; ring
      rw [← e] at this; exact_mod_cast this
  let P : Finset (ℕ × ℕ × ℕ) := (range D ×ˢ (range 3 ×ˢ range (20 * D ^ 2))).filter
    (fun x => x.2.1 ∈ Jsel x.1 D ∧ A x.1 x.2.1 ≤ x.2.2 ∧ x.2.2 < A x.1 x.2.1 + L ∧ accC x.2.2 = true)
  have hmem : ∀ x ∈ P, nf x ∈ (Icc (189 * D ^ 3) (207 * D ^ 3 - 5 * D)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro x hx
    obtain ⟨u, j, m⟩ := x
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hu, hj, _⟩, _, hA1, hA2, hacc⟩ := hx
    obtain ⟨hlo, hhi⟩ := hwin u j m hu hj hA1 hA2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, by omega⟩, ?_⟩
    set s := 3 * m + 153 * D ^ 2 - 5 with hs
    have hs3 : s % 3 = 1 := by omega
    have hsm : (s + 5) / 3 - 51 * D ^ 2 = m := by omega
    have hs5 : s + 5 ≤ 207 * D ^ 2 := by
      have h0 : Qj u j + D * s + D ≤ 207 * D ^ 3 - 5 * D := hhi
      have h1 : D * s + D ≤ 207 * D ^ 3 - 5 * D := by omega
      have e5 : 5 * D ≤ 207 * D ^ 3 := by nlinarith
      have : D * (s + 5) ≤ D * (207 * D ^ 2) := by
        have e2 : D * (207 * D ^ 2) = 207 * D ^ 3 := by ring
        rw [Nat.mul_add, e2]; omega
      exact Nat.le_of_mul_le_mul_left this hD0
    have hsix : SumOfAtMost 3 6 (D * s) := by
      apply six_class122 D s hs3 (by omega)
      rw [hsm]
      rcases accC_sound m hacc with h | ⟨h4, hne⟩
      · exact Or.inr ⟨h, hs5⟩
      · exact Or.inl ⟨h4, hne, by omega⟩
    have := seven_of_six_add (D * s) (2 * (u + j * D)) hsix
    simpa [nf, Qj] using this
  have hinj : Set.InjOn nf P := by
    intro x hx y hy hxy
    obtain ⟨u, j, m⟩ := x; obtain ⟨u', j', m'⟩ := y
    simp only [P, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    obtain ⟨⟨hu, hj, _⟩, hJ, _, _, _⟩ := hx
    obtain ⟨⟨hu', hj', _⟩, hJ', _, _, _⟩ := hy
    simp only [nf, Qj] at hxy
    have hmD : tet (2 * u) % D = tet (2 * u') % D := by
      have e1 := congrArg (· % D) hxy
      simp only [Nat.add_mul_mod_self_left] at e1
      rw [tet_two_shift_dvd u D j i hD, tet_two_shift_dvd u' D j' i hD] at e1; exact e1
    have hu_eq : u = u' := by
      have := tet_two_mod_inj i u u' hmD
      rw [← hD, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at this; exact this
    subst hu_eq
    have hm3 : tet (2 * (u + j * D)) % 3 = tet (2 * (u + j' * D)) % 3 := by
      have e1 := congrArg (· % 3) hxy
      have a1 : (3 * m + 153 * D ^ 2 - 5) % 3 = 1 := by omega
      have a2 : (3 * m' + 153 * D ^ 2 - 5) % 3 = 1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, a1, Nat.add_mod (tet (2 * (u + j' * D))), Nat.mul_mod D, a2] at e1
      omega
    have hjj : j = j' := by
      simp only [Jsel, Finset.mem_filter, Finset.mem_range] at hJ hJ'
      rcases lt_trichotomy j j' with h | h | h
      · exact absurd hm3 (hJ'.2 j h)
      · exact h
      · exact absurd hm3.symm (hJ.2 j' h)
    subst hjj
    have h1 := Nat.add_left_cancel hxy
    have h2 := Nat.eq_of_mul_eq_mul_left hD0 h1
    have : m = m' := by omega
    rw [this]
  have hP : (∑ u ∈ range D, (Jsel u D).card) * ((L / 6144) * 2299) ≤ P.card := by
    have hcard : P.card = ∑ u ∈ range D, ∑ j ∈ range 3, ((range (20 * D ^ 2)).filter (fun m =>
        j ∈ Jsel u D ∧ A u j ≤ m ∧ m < A u j + L ∧ accC m = true)).card := by
      simp only [P]
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.card_filter]
    rw [hcard, Finset.sum_mul]
    apply Finset.sum_le_sum; intro u hu
    rw [Finset.mem_range] at hu
    have hJ : (Jsel u D).card * ((L / 6144) * 2299)
        = ∑ j ∈ range 3, if j ∈ Jsel u D then (L / 6144) * 2299 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 2; ext j; simp only [Jsel, Finset.mem_filter, Finset.mem_range]; tauto
    rw [hJ]
    apply Finset.sum_le_sum; intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hJj
    · refine le_trans (accC_run (A u j) L) (Finset.card_le_card ?_)
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
      refine ⟨?_, hJj, hm.1.1, hm.1.2, hm.2⟩
      obtain ⟨_, f2⟩ := floor_facts (yv u j) (3 * D) (by omega)
      have hy : yv u j ≤ 36 * D ^ 3 + 5 * D := by simp only [yv]; omega
      have : 3 * D * A u j ≤ 3 * D * (12 * D ^ 2 + 3) := by simp only [A]; nlinarith
      have hA : A u j ≤ 12 * D ^ 2 + 3 := Nat.le_of_mul_le_mul_left this (by omega)
      have : L ≤ 6 * D ^ 2 := by omega
      nlinarith [hm.1.2]
    · exact Nat.zero_le _
  refine ⟨P.image nf, fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmem x hx,
    by rw [Finset.card_image_of_injOn hinj]; exact hP, ?_⟩
  intro y hy
  obtain ⟨⟨u, j, m⟩, hx, rfl⟩ := Finset.mem_image.mp hy
  simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
  obtain ⟨⟨hu, hj, _⟩, hJ, _, _, _⟩ := hx
  refine ⟨u, hu, j, hJ, ?_, ?_⟩
  · simp only [nf, Qj, Nat.add_mul_mod_self_left]; exact tet_two_shift_dvd u D j i hD
  · simp only [nf, Qj]
    have a1 : (3 * m + 153 * D ^ 2 - 5) % 3 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, a1]; simp [Nat.add_mod]

/-- **Finite count** (any `i ≥ 3`). -/
theorem seven_count_dyadic (i : ℕ) (hi : 3 ≤ i) :
    (∑ u ∈ range (2 ^ i), (Jsel u (2 ^ i)).card) * (((6 * (2 ^ i) ^ 2 - 2) / 6144) * 2299) ≤
      ((Icc (189 * (2 ^ i) ^ 3) (207 * (2 ^ i) ^ 3 - 5 * 2 ^ i)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  obtain ⟨S, hS, hc, _⟩ := old_set i hi
  exact hc.trans (Finset.card_le_card hS)


lemma tet2_mod3_period (x : ℕ) : tet (2 * (x + 9)) % 3 = tet (2 * x) % 3 := by
  have h := tet_two_sub (x + 9) x
  have h3 : (3 : ℤ) ∣ (tet (2 * (x + 9)) : ℤ) - tet (2 * x) :=
    ⟨4 * (((x : ℤ) + 9) ^ 2 + ((x : ℤ) + 9) * x + (x : ℤ) ^ 2) - 1, by push_cast at h; linarith⟩
  omega

lemma tet2_mod3_red (x : ℕ) : tet (2 * x) % 3 = tet (2 * (x % 9)) % 3 := by
  conv_lhs => rw [← Nat.mod_add_div x 9]
  generalize x / 9 = q
  induction q with
  | zero => simp
  | succ q ih => rw [show x % 9 + 9 * (q + 1) = (x % 9 + 9 * q) + 9 by ring, tet2_mod3_period, ih]

lemma Jsel_red (u D : ℕ) : Jsel u D = Jsel (u % 9) (D % 9) := by
  unfold Jsel
  apply Finset.filter_congr
  intro j _
  have e : ∀ j' : ℕ, tet (2 * (u + j' * D)) % 3 = tet (2 * (u % 9 + j' * (D % 9))) % 3 := by
    intro j'
    rw [tet2_mod3_red, tet2_mod3_red (u % 9 + j' * (D % 9))]
    congr 3; simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  simp only [e]

/-- The kernel-checked `h`-table (sum over a full period of `u mod 9`). -/
lemma Jsel_table : ((Jsel 0 1).card, (Jsel 1 1).card, (Jsel 2 1).card) = (2, 2, 3) ∧
    ((List.range 9).map fun a => (Jsel a 1).card).sum = 21 ∧ ((List.range 9).map fun a => (Jsel a 2).card).sum = 21 ∧
    ((List.range 9).map fun a => (Jsel a 7).card).sum = 21 ∧ ((List.range 9).map fun a => (Jsel a 8).card).sum = 21 ∧
    ((List.range 9).map fun a => (Jsel a 4).card).sum = 15 ∧ ((List.range 9).map fun a => (Jsel a 5).card).sum = 15 := by
  decide +kernel

lemma lrs (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma Jsel_sum (D d c : ℕ) (hd : D % 9 = d) (hc : ((List.range 9).map fun a => (Jsel a d).card).sum = c) :
    (D / 9) * c ≤ ∑ u ∈ range D, (Jsel u D).card := by
  have e : ∀ u, (Jsel u D).card = (Jsel (u % 9) d).card := fun u => by rw [Jsel_red, hd]
  rw [Finset.sum_congr rfl (fun u _ => e u)]
  have h := sum_lb_periodic 9 (fun u => (Jsel (u % 9) d).card) (fun x => by simp) 0 D
  simp only [zero_add] at h
  have hc' : ∑ i ∈ range 9, (Jsel (i % 9) d).card = c := by
    rw [← hc, lrs]; exact Finset.sum_congr rfl (fun a ha => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)])
  rw [hc'] at h; exact h

lemma pow2_mod9 (i : ℕ) : 2 ^ i % 9 = 1 ∨ 2 ^ i % 9 = 2 ∨ 2 ^ i % 9 = 4 ∨ 2 ^ i % 9 = 8 ∨ 2 ^ i % 9 = 7 ∨
    2 ^ i % 9 = 5 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; omega

/-- **Explicit finite lower bound** for original `n ∈ [189D³, 207D³ − 5D]`, `D = 2^i`, `i ≥ 3`:
factor 21 when `D mod 9 ∈ {1,2,7,8}` (`i ≡ 0,1,3,4 mod 6`), 15 otherwise. -/
theorem seven_count_dyadic_explicit (i : ℕ) (hi : 3 ≤ i) :
    (2 ^ i / 9) * (if 2 ^ i % 9 = 4 ∨ 2 ^ i % 9 = 5 then 15 else 21) * (((6 * (2 ^ i) ^ 2 - 2) / 6144) * 2299) ≤
      ((Icc (189 * (2 ^ i) ^ 3) (207 * (2 ^ i) ^ 3 - 5 * 2 ^ i)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  refine le_trans ?_ (seven_count_dyadic i hi)
  apply Nat.mul_le_mul_right
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := Jsel_table.2
  rcases pow2_mod9 i with h | h | h | h | h | h <;> simp only [h] <;> norm_num
  · exact Jsel_sum _ 1 21 h t1
  · exact Jsel_sum _ 2 21 h t2
  · exact Jsel_sum _ 4 15 h t5
  · exact Jsel_sum _ 8 21 h t4
  · exact Jsel_sum _ 7 21 h t3
  · exact Jsel_sum _ 5 15 h t6

end Tetrahedral

#print axioms Tetrahedral.seven_count_dyadic
#print axioms Tetrahedral.seven_count_dyadic_explicit
