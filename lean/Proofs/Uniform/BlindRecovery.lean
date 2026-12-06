import Proofs.Uniform.SevenCountDyadic

/-!
# Recovering the blind family with equal centres `(5D, 5D, 5D)`

`D = 2^i`, `i ≥ 4`, interval `I = [189D³, 207D³ − 5D]`.  For `u < D` and a residue `c` of `s₀ mod 3` missed by all
three old indices (`missedC u D`: `Q(2u) + Dc ≢ Q(k_j) + D (mod 3)` for `j < 3`), take `k = 2u`,
`n = Q(2u) + D·s₀` with `s₀ ≡ c (mod 3)`, `5 ∣ s₀`, `(s₀/5 + 1) mod 8 ∈ {1,2,3,5,6}`.  With `H = 5D`,
`m = s₀/5 − 25D² + 1`, `n = Q(2u) + H³ − H + H·m`, `0 ≤ m ≤ H²`, `m ≡ s₀/5 + 1 (mod 8)` non-exceptional.
In every 120 consecutive `s₀` (40 steps of the class `c`) exactly five qualify.  These `n` are disjoint from the
old image (same `u` by the dyadic selector, different class of `n mod 3`).
-/

namespace Tetrahedral

open Simplex Finset

def missedC (u D : ℕ) : Finset ℕ :=
  (range 3).filter (fun c => ((List.range 3).all fun j => (tet (2 * u) + D * c) % 3 != (tet (2 * (u + j * D)) + D) % 3) = true)

lemma missedC_red (u D : ℕ) : missedC u D = missedC (u % 9) (D % 9) := by
  unfold missedC
  apply Finset.filter_congr
  intro c _
  have e : ∀ j' : ℕ, tet (2 * (u + j' * D)) % 3 = tet (2 * (u % 9 + j' * (D % 9))) % 3 := by
    intro j'
    rw [tet2_mod3_red, tet2_mod3_red (u % 9 + j' * (D % 9))]
    congr 3; simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have eA : (tet (2 * u) + D * c) % 3 = (tet (2 * (u % 9)) + D % 9 * c) % 3 := by
    have h1 := tet2_mod3_red u
    rw [Nat.add_mod, h1, Nat.mul_mod, Nat.add_mod (tet (2 * (u % 9))), Nat.mul_mod (D % 9),
      show D % 9 % 3 = D % 3 by omega]
  have eB : ∀ j', (tet (2 * (u + j' * D)) + D) % 3 = (tet (2 * (u % 9 + j' * (D % 9))) + D % 9) % 3 := by
    intro j'; rw [Nat.add_mod, e j', Nat.add_mod (tet (2 * (u % 9 + j' * (D % 9))))]; congr 2; omega
  simp only [eA, eB]

lemma missedC_table :
    ((List.range 9).map fun a => (missedC a 1).card).sum = 6 ∧ ((List.range 9).map fun a => (missedC a 2).card).sum = 6 ∧
    ((List.range 9).map fun a => (missedC a 7).card).sum = 6 ∧ ((List.range 9).map fun a => (missedC a 8).card).sum = 6 ∧
    ((List.range 9).map fun a => (missedC a 4).card).sum = 12 ∧ ((List.range 9).map fun a => (missedC a 5).card).sum = 12 := by
  decide +kernel

def predN (c s : ℕ) : Bool :=
  s % 3 == c && s % 5 == 0 && ((s / 5 + 1) % 8 == 1 || (s / 5 + 1) % 8 == 2 || (s / 5 + 1) % 8 == 3 ||
    (s / 5 + 1) % 8 == 5 || (s / 5 + 1) % 8 == 6)

lemma predN_count : ∀ c < 3, ((range 120).filter (fun s => predN c s = true)).card = 5 := by decide +kernel

lemma predN_periodic (c x : ℕ) : predN c (x + 120) = predN c x := by
  simp only [predN]
  rw [show (x + 120) % 3 = x % 3 by omega, show (x + 120) % 5 = x % 5 by omega,
    show ((x + 120) / 5 + 1) % 8 = (x / 5 + 1) % 8 by omega]

lemma predN_run (c A L : ℕ) (hc : c < 3) : (L / 120) * 5 ≤ ((Ico A (A + L)).filter (fun s => predN c s = true)).card := by
  rw [card_filter_Ico_eq_sum]
  have h := sum_lb_periodic 120 (fun s => if predN c s = true then 1 else 0)
    (fun x => by simp only [predN_periodic]) A L
  rw [← predN_count c hc, Finset.card_filter]; exact h

theorem seven_count_blind (i : ℕ) (hi : 4 ≤ i) :
    (∑ u ∈ range (2 ^ i), (Jsel u (2 ^ i)).card) * (((6 * (2 ^ i) ^ 2 - 2) / 6144) * 2299) +
      (∑ u ∈ range (2 ^ i), (missedC u (2 ^ i)).card) * (((18 * (2 ^ i) ^ 2 - 6) / 120) * 5) ≤
      ((Icc (189 * (2 ^ i) ^ 3) (207 * (2 ^ i) ^ 3 - 5 * 2 ^ i)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  obtain ⟨S, hS, hSc, hSr⟩ := old_set i (by omega)
  set D := 2 ^ i with hD
  have hD16 : 16 ≤ D := by rw [hD]; calc 16 = 2 ^ 4 := by norm_num
                                      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have hD0 : 0 < D := by omega
  have hD8 : (25 * D ^ 2) % 8 = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, D = 4 * d := ⟨2 ^ (i - 2), by rw [hD, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega⟩
    rw [hd]; ring_nf; omega
  set L := 18 * D ^ 2 - 6 with hL
  let Q0 : ℕ → ℕ := fun u => tet (2 * u)
  let A : ℕ → ℕ := fun u => (189 * D ^ 3 - Q0 u + D - 1) / D
  have hQlt : ∀ u, u < D → 3 * Q0 u < 4 * D ^ 3 := fun u hu => tet_two_lt u D hu
  let nf : ℕ × ℕ × ℕ → ℕ := fun x => Q0 x.1 + D * x.2.2
  let P : Finset (ℕ × ℕ × ℕ) := (range D ×ˢ (range 3 ×ˢ range (300 * D ^ 2))).filter
    (fun x => x.2.1 ∈ missedC x.1 D ∧ A x.1 ≤ x.2.2 ∧ x.2.2 < A x.1 + L ∧ predN x.2.1 x.2.2 = true)
  -- window
  have hwin : ∀ u s, u < D → A u ≤ s → s < A u + L → 189 * D ^ 3 ≤ Q0 u + D * s ∧ Q0 u + D * s ≤ 207 * D ^ 3 - 5 * D ∧
      125 * D ^ 2 ≤ s ∧ s ≤ 207 * D ^ 2 := by
    intro u s hu h1 h2
    have hq := hQlt u hu
    have hfl := Nat.div_add_mod (189 * D ^ 3 - Q0 u + D - 1) D
    have hml := Nat.mod_lt (189 * D ^ 3 - Q0 u + D - 1) hD0
    have p1 : D * A u ≤ D * s := Nat.mul_le_mul_left _ h1
    have p2 : D * (s + 1) ≤ D * (A u + L) := Nat.mul_le_mul_left _ h2
    have hL6 : 6 ≤ 18 * D ^ 2 := by nlinarith
    have hDA1 : 189 * D ^ 3 - Q0 u ≤ D * A u := by simp only [A]; omega
    have hDA2 : D * A u ≤ 189 * D ^ 3 - Q0 u + D - 1 := by simp only [A]; omega
    have hq' : Q0 u ≤ 189 * D ^ 3 := by nlinarith
    have hDL : D * L = 18 * D ^ 3 - 6 * D := by rw [hL, Nat.mul_sub]; ring_nf
    have e3 : 6 * D ≤ 18 * D ^ 3 := by nlinarith
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Nat.mul_add, mul_one, Nat.mul_add, hDL] at p2
      have : 5 * D ≤ 207 * D ^ 3 := by nlinarith
      omega
    · have : D * (125 * D ^ 2) ≤ D * s := by
        have e : D * (125 * D ^ 2) = 125 * D ^ 3 := by ring
        rw [e]; omega
      exact Nat.le_of_mul_le_mul_left this hD0
    · have : D * s ≤ D * (207 * D ^ 2) := by
        have e : D * (207 * D ^ 2) = 207 * D ^ 3 := by ring
        rw [Nat.mul_add, mul_one, Nat.mul_add, hDL] at p2
        rw [e]; omega
      exact Nat.le_of_mul_le_mul_left this hD0
  have hmem : ∀ x ∈ P, nf x ∈ (Icc (189 * D ^ 3) (207 * D ^ 3 - 5 * D)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro x hx
    obtain ⟨u, c, s⟩ := x
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hu, hc, _⟩, _, h1, h2, hp⟩ := hx
    obtain ⟨hlo, hhi, hs1, hs2⟩ := hwin u s hu h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    simp only [predN, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨_, h5⟩, h8⟩ := hp
    obtain ⟨w, rfl⟩ : 5 ∣ s := Nat.dvd_of_mod_eq_zero h5
    have hw : 5 * w / 5 = w := by omega
    rw [hw] at h8
    set m := w + 1 - 25 * D ^ 2 with hm
    have hm8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
    have hsix : SumOfAtMost 3 6 (D * (5 * w)) := by
      refine six_of_divisor (D * (5 * w)) (5 * D) m ?_ (notExc_of_mod8_set m hm8) ?_
      · have : (5 * D) ^ 2 = 25 * D ^ 2 := by ring
        rw [this]; omega
      · have h6 := six_mul_tet_int (5 * D)
        have hmz : (m : ℤ) = w + 1 - 25 * (D : ℤ) ^ 2 := by
          have : 25 * D ^ 2 ≤ w + 1 := by nlinarith
          rw [hm]; push_cast [this]; ring
        have : ((D * (5 * w) : ℕ) : ℤ) = 6 * tet (5 * D) + ((5 * D : ℕ) : ℤ) * m := by
          rw [hmz]; push_cast at h6 ⊢; rw [h6]; ring
        exact_mod_cast this
    have := seven_of_six_add (D * (5 * w)) (2 * u) hsix
    simpa [nf, Q0] using this
  have hinj : Set.InjOn nf P := by
    intro x hx y hy hxy
    obtain ⟨u, c, s⟩ := x; obtain ⟨u', c', s'⟩ := y
    simp only [P, Finset.coe_filter, Finset.mem_product, Finset.mem_range] at hx hy
    obtain ⟨⟨hu, _, _⟩, _, _, _, hp⟩ := hx
    obtain ⟨⟨hu', _, _⟩, _, _, _, hp'⟩ := hy
    simp only [nf, Q0] at hxy
    have hmD : tet (2 * u) % D = tet (2 * u') % D := by
      have e1 := congrArg (· % D) hxy; simpa [Nat.add_mul_mod_self_left] using e1
    have hu_eq : u = u' := by
      have := tet_two_mod_inj i u u' hmD
      rw [← hD, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at this; exact this
    subst hu_eq
    have hs : s = s' := Nat.eq_of_mul_eq_mul_left hD0 (Nat.add_left_cancel hxy)
    subst hs
    simp only [predN, Bool.and_eq_true, beq_iff_eq] at hp hp'
    have : c = c' := by rw [← hp.1.1, ← hp'.1.1]
    rw [this]
  have hP : (∑ u ∈ range D, (missedC u D).card) * ((L / 120) * 5) ≤ P.card := by
    have hcard : P.card = ∑ u ∈ range D, ∑ c ∈ range 3, ((range (300 * D ^ 2)).filter (fun s =>
        c ∈ missedC u D ∧ A u ≤ s ∧ s < A u + L ∧ predN c s = true)).card := by
      simp only [P]
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.card_filter]
    rw [hcard, Finset.sum_mul]
    apply Finset.sum_le_sum; intro u hu
    rw [Finset.mem_range] at hu
    have hJ : (missedC u D).card * ((L / 120) * 5)
        = ∑ c ∈ range 3, if c ∈ missedC u D then (L / 120) * 5 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 2; ext c; simp only [missedC, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h; exact ⟨h.1, h.1, h.2⟩
      · intro h; exact ⟨h.1, h.2.2⟩
    rw [hJ]
    apply Finset.sum_le_sum; intro c hc
    rw [Finset.mem_range] at hc
    split_ifs with hcm
    · refine le_trans (predN_run c (A u) L hc) (Finset.card_le_card ?_)
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hs ⊢
      refine ⟨?_, hcm, hs.1.1, hs.1.2, hs.2⟩
      have := (hwin u s hu hs.1.1 hs.1.2).2.2.2
      nlinarith
    · exact Nat.zero_le _
  -- disjointness with the old image
  let Snew := P.image nf
  have hdisj : Disjoint S Snew := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨u, hu, j, hj, h1, h2⟩ := hSr n hn
    obtain ⟨⟨u', c, s⟩, hx, rfl⟩ := Finset.mem_image.mp hn'
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hu', _, _⟩, hcm, _, _, hp⟩ := hx
    simp only [nf, Q0, Nat.add_mul_mod_self_left] at h1 h2
    have hu_eq : u' = u := by
      have := tet_two_mod_inj i u' u (by rw [← hD]; exact h1)
      rw [← hD, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at this; exact this
    subst hu_eq
    simp only [missedC, Finset.mem_filter, Finset.mem_range, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hcm
    simp only [predN, Bool.and_eq_true, beq_iff_eq] at hp
    have hj3 : j < 3 := by simp only [Jsel, Finset.mem_filter, Finset.mem_range] at hj; exact hj.1
    apply hcm.2 j hj3
    rw [← h2, ← hp.1.1]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hsub : S ∪ Snew ⊆ (Icc (189 * D ^ 3) (207 * D ^ 3 - 5 * D)).filter (fun n => SumOfAtMost 3 7 n) :=
    Finset.union_subset hS (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmem x hx)
  calc _ ≤ S.card + Snew.card := Nat.add_le_add hSc (by rw [Finset.card_image_of_injOn hinj]; exact hP)
    _ = (S ∪ Snew).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub


lemma missedC_sum (D d c : ℕ) (hd : D % 9 = d) (hc : ((List.range 9).map fun a => (missedC a d).card).sum = c) :
    (D / 9) * c ≤ ∑ u ∈ range D, (missedC u D).card := by
  have e : ∀ u, (missedC u D).card = (missedC (u % 9) d).card := fun u => by rw [missedC_red, hd]
  rw [Finset.sum_congr rfl (fun u _ => e u)]
  have h := sum_lb_periodic 9 (fun u => (missedC (u % 9) d).card) (fun x => by simp) 0 D
  simp only [zero_add] at h
  have hc' : ∑ i ∈ range 9, (missedC (i % 9) d).card = c := by
    rw [← hc, lrs]; exact Finset.sum_congr rfl (fun a ha => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)])
  rw [hc'] at h; exact h

/-- **Explicit combined bound**, `D = 2^i`, `i ≥ 4`: old three-index count plus the blind family at `H = 5D`.
Limits `(7/9)(2299/6144) + 1/36 ≈ 0.3188` (`D mod 9 ∈ {1,2,7,8}`), `(5/9)(2299/6144) + 1/18 ≈ 0.2634` (`{4,5}`). -/
theorem seven_count_blind_explicit (i : ℕ) (hi : 4 ≤ i) :
    (2 ^ i / 9) * (if 2 ^ i % 9 = 4 ∨ 2 ^ i % 9 = 5 then 15 else 21) * (((6 * (2 ^ i) ^ 2 - 2) / 6144) * 2299) +
      (2 ^ i / 9) * (if 2 ^ i % 9 = 4 ∨ 2 ^ i % 9 = 5 then 12 else 6) * (((18 * (2 ^ i) ^ 2 - 6) / 120) * 5) ≤
      ((Icc (189 * (2 ^ i) ^ 3) (207 * (2 ^ i) ^ 3 - 5 * 2 ^ i)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_right _ ?_)) (seven_count_blind i hi)
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := Jsel_table.2
    rcases pow2_mod9 i with h | h | h | h | h | h <;> simp only [h] <;> norm_num
    · exact Jsel_sum _ 1 21 h t1
    · exact Jsel_sum _ 2 21 h t2
    · exact Jsel_sum _ 4 15 h t5
    · exact Jsel_sum _ 8 21 h t4
    · exact Jsel_sum _ 7 21 h t3
    · exact Jsel_sum _ 5 15 h t6
  · obtain ⟨t1, t2, t7, t8, t4, t5⟩ := missedC_table
    rcases pow2_mod9 i with h | h | h | h | h | h <;> simp only [h] <;> norm_num
    · exact missedC_sum _ 1 6 h t1
    · exact missedC_sum _ 2 6 h t2
    · exact missedC_sum _ 4 12 h t4
    · exact missedC_sum _ 8 6 h t8
    · exact missedC_sum _ 7 6 h t7
    · exact missedC_sum _ 5 12 h t5

end Tetrahedral

#print axioms Tetrahedral.seven_count_blind
#print axioms Tetrahedral.seven_count_blind_explicit
