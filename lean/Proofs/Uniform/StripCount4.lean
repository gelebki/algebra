import Proofs.Uniform.StripCount

/-! Strip counting with residues mod 4096 (`l ≥ 16`); see `StripCount`. -/

namespace Tetrahedral

open Simplex Finset

/-- **Strip counting lemma, residues mod 4096.** -/
theorem strip_count4 (l q0 q1 : ℕ) (hl : 16 ≤ l) (hq : q0 ≤ q1) (good : ℕ → ℕ → ℕ → Bool)
    (hs : ∀ t S, t < 2 ^ l → (200 + q0) * 16 * (2 ^ l) ^ 3 ≤ tet (2 * t) + 2 ^ l * S →
      tet (2 * t) + 2 ^ l * S < (200 + q1) * 16 * (2 ^ l) ^ 3 →
      good (16 * t / 2 ^ l) (t % 4096) (S % 4096) = true → SumOfAtMost 3 7 (tet (2 * t) + 2 ^ l * S)) :
    (q1 - q0) * (2 ^ l) ^ 3 * (∑ τ ∈ range 16, ∑ a ∈ range 4096, ((range 4096).filter (fun b => good τ a b = true)).card)
      ≤ 2 ^ 24 * ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
          (fun n => SumOfAtMost 3 7 n)).card := by
  classical
  set D := 2 ^ l with hDdef
  obtain ⟨E, hE⟩ : ∃ E, D = 65536 * E := ⟨2 ^ (l - 16), by
    rw [hDdef, show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add]; congr 1; omega⟩
  have hD0 : 0 < D := by positivity
  set A' := (200 + q0) * 16 * D ^ 2 with hA'
  set B' := (200 + q1) * 16 * D ^ 2 with hB'
  have hAB : (200 + q0) * 16 * D ^ 3 = D * A' := by rw [hA']; ring
  have hBB : (200 + q1) * 16 * D ^ 3 = D * B' := by rw [hB']; ring
  let e : ℕ → ℕ := fun t => tet (2 * t)
  -- tet(2t)/D ≤ A' for t < D
  have he1 : ∀ t, t < D → e t / D ≤ A' := by
    intro t ht
    have h := tet_two_lt t D ht
    have : e t < D * A' := by
      have : 3 * e t < 3 * (D * A') := by
        calc 3 * e t < 4 * D ^ 3 := h
          _ ≤ 3 * (D * A') := by rw [hA']; nlinarith [pow_pos hD0 3]
      omega
    exact Nat.le_of_lt_succ (by rw [Nat.div_lt_iff_lt_mul hD0]; nlinarith)
  let p : ℕ → ℕ → Prop := fun t S => good (16 * t / D) (t % 4096) (S % 4096) = true
  let inner : ℕ → Finset ℕ := fun t =>
    ((Ico (A' - e t / D) (B' - e t / D)).filter (fun S => p t S)).image (fun S => e t + D * S)
  let Fn := (range D).biUnion inner
  have hsub : Fn ⊆ (Ico ((200 + q0) * 16 * D ^ 3) ((200 + q1) * 16 * D ^ 3)).filter (fun n => SumOfAtMost 3 7 n) := by
    intro n hn
    simp only [Fn, inner, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Ico] at hn
    obtain ⟨t, ht, S, ⟨⟨hS1, hS2⟩, hp⟩, rfl⟩ := hn
    have hdm := Nat.div_add_mod (e t) D
    have hmlt := Nat.mod_lt (e t) hD0
    have h1 := he1 t ht
    have hlo : D * A' ≤ e t + D * S := by
      have : A' ≤ e t / D + S := by omega
      have := Nat.mul_le_mul_left D this
      rw [Nat.mul_add] at this; omega
    have hhi : e t + D * S < D * B' := by
      have : e t / D + S + 1 ≤ B' := by omega
      have := Nat.mul_le_mul_left D this
      rw [Nat.mul_add, Nat.mul_add] at this; omega
    rw [hAB, hBB]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
    exact hs t S ht (by rw [hAB]; exact hlo) (by rw [hBB]; exact hhi) hp
  have hcard : Fn.card = ∑ t ∈ range D, (inner t).card := by
    apply Finset.card_biUnion
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro n hnx hny
    simp only [inner, Finset.mem_image] at hnx hny
    obtain ⟨S, _, rfl⟩ := hnx
    obtain ⟨S', _, hS'⟩ := hny
    have hm : tet (2 * x) % 2 ^ l = tet (2 * y) % 2 ^ l := by
      have h1 : (e x + D * S) % D = e x % D := by simp
      have h2 : (e y + D * S') % D = e y % D := by simp
      rw [hS'] at h2; rw [h1] at h2; exact h2
    have := tet_two_mod_inj l x y hm
    rw [Finset.mem_coe, Finset.mem_range] at hx hy
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact hxy this
  -- count per t
  set cb : ℕ → ℕ → ℕ := fun τ a => ((range 4096).filter (fun b => good τ a b = true)).card with hcb
  have hinner : ∀ t, t < D → (inner t).card = ((q1 - q0) * 16777216 * E * E) * cb (16 * t / D) (t % 4096) := by
    intro t ht
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have : D * x = D * y := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left hD0 this)]
    have h1 := he1 t ht
    have hB : B' = A' + 4096 * ((q1 - q0) * 16777216 * E * E) := by
      rw [hA', hB', hE]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      simp only [Nat.add_sub_cancel_left]; ring
    have hlen : B' - e t / D = (A' - e t / D) + 4096 * ((q1 - q0) * 16777216 * E * E) := by omega
    have hper := sum_block_periodic 4096 (fun x => if p t x then 1 else 0)
      (fun x => by simp only [p, Nat.add_mod_right]) (A' - e t / D) ((q1 - q0) * 16777216 * E * E)
    rw [hlen, card_filter_Ico_eq_sum, hper, hcb]
    simp only [Finset.card_filter]
    refine congrArg (fun x => (q1 - q0) * 16777216 * E * E * x) (Finset.sum_congr rfl ?_)
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [p, Nat.mod_eq_of_lt hi]
  have hsum : ∑ t ∈ range D, (inner t).card
      = ((q1 - q0) * 16777216 * E * E) * E * ∑ τ ∈ range 16, ∑ a ∈ range 4096, cb τ a := by
    rw [Finset.sum_congr rfl (fun t ht => hinner t (Finset.mem_range.mp ht))]
    have hτeq : ∀ τ ∈ range 16, ∑ i ∈ range (4096 * E),
        cb (16 * (τ * (4096 * E) + i) / (4096 * E * 16)) ((τ * (4096 * E) + i) % 4096)
        = E * ∑ a ∈ range 4096, cb τ a := by
      intro τ _
      have hb : ∀ i ∈ range (4096 * E), cb (16 * (τ * (4096 * E) + i) / (4096 * E * 16)) ((τ * (4096 * E) + i) % 4096)
          = cb τ ((τ * (4096 * E) + i) % 4096) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hE0 : 0 < 4096 * E := by omega
        have : 16 * (τ * (4096 * E) + i) / (4096 * E * 16) = τ := by
          rw [show 16 * (τ * (4096 * E) + i) = (τ * (4096 * E) + i) * 16 by ring,
            Nat.mul_div_mul_right _ _ (by norm_num : 0 < 16), Nat.add_comm, Nat.add_mul_div_right _ _ hE0,
            Nat.div_eq_of_lt hi, zero_add]
        rw [this]
      rw [Finset.sum_congr rfl hb]
      have h := sum_block_periodic 4096 (fun x => cb τ (x % 4096)) (fun x => by simp) (τ * (4096 * E)) E
      rw [h]
      exact congrArg (fun x => E * x) <| Finset.sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)])
    rw [← Finset.mul_sum, show D = (4096 * E) * 16 by rw [hE]; ring, sum_bins, Finset.sum_congr rfl hτeq,
      ← Finset.mul_sum]
    ring
  have hmain := Finset.card_le_card hsub
  rw [hcard, hsum] at hmain
  have hD3 : D ^ 3 = 2 ^ 24 * (16777216 * E ^ 3) := by rw [hE]; ring
  calc (q1 - q0) * D ^ 3 * (∑ τ ∈ range 16, ∑ a ∈ range 4096, cb τ a)
      = 2 ^ 24 * ((q1 - q0) * 16777216 * E * E * E * ∑ τ ∈ range 16, ∑ a ∈ range 4096, cb τ a) := by
        rw [hD3]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmain

end Tetrahedral
