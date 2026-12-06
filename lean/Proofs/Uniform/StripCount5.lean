import Proofs.Uniform.StripCount

/-!
# Strip counting with residues mod 4096 and mod 5 (lower bound)

Joint residues `(x mod 4096, x mod 5)` have period `P = 20480`.  θ-bins (`D/16` values of `t`) and `S`-runs
(`(q₁-q₀)·16D²` values) are not multiples of `P`, so the count is a lower bound with floors:
`⌊W/P⌋·⌊M/P⌋·C₅ ≤ #{seven in the chunk}`, `W = (q₁-q₀)·16D²`, `M = D/16`.
-/

namespace Tetrahedral

open Simplex Finset

lemma sum_lb_periodic (P : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f (x + P) = f x) (s W : ℕ) :
    (W / P) * ∑ i ∈ range P, f i ≤ ∑ i ∈ range W, f (s + i) := by
  rw [← sum_block_periodic P f hf s (W / P)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.mul_div_le W P))

/-- **Strip counting lemma, residues mod 4096 and mod 5.** -/
theorem strip_count5 (Q : ℕ → Prop) [DecidablePred Q] (l q0 q1 : ℕ) (hl : 16 ≤ l) (hq : q0 ≤ q1)
    (good : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hs : ∀ t S, t < 2 ^ l → (200 + q0) * 16 * (2 ^ l) ^ 3 ≤ tet (2 * t) + 2 ^ l * S →
      tet (2 * t) + 2 ^ l * S < (200 + q1) * 16 * (2 ^ l) ^ 3 →
      good (16 * t / 2 ^ l) (t % 4096) (S % 4096) (t % 5) (S % 5) = true →
      Q (tet (2 * t) + 2 ^ l * S)) :
    ((q1 - q0) * 16 * (2 ^ l) ^ 2 / 20480) * ((2 ^ l / 16) / 20480) *
      (∑ τ ∈ range 16, ∑ y ∈ range 20480,
        ((range 20480).filter (fun x => good τ (y % 4096) (x % 4096) (y % 5) (x % 5) = true)).card)
      ≤ ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
          (fun n => Q n)).card := by
  set D := 2 ^ l with hDdef
  obtain ⟨E, hE⟩ : ∃ E, D = 65536 * E := ⟨2 ^ (l - 16), by
    rw [hDdef, show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add]; congr 1; omega⟩
  have hD0 : 0 < D := by positivity
  set A' := (200 + q0) * 16 * D ^ 2 with hA'
  set B' := (200 + q1) * 16 * D ^ 2 with hB'
  set W := (q1 - q0) * 16 * D ^ 2 with hW
  have hAB : (200 + q0) * 16 * D ^ 3 = D * A' := by rw [hA']; ring
  have hBB : (200 + q1) * 16 * D ^ 3 = D * B' := by rw [hB']; ring
  let e : ℕ → ℕ := fun t => tet (2 * t)
  have he1 : ∀ t, t < D → e t / D ≤ A' := by
    intro t ht
    have h := tet_two_lt t D ht
    have : e t < D * A' := by
      have : 3 * e t < 3 * (D * A') := by
        calc 3 * e t < 4 * D ^ 3 := h
          _ ≤ 3 * (D * A') := by rw [hA']; nlinarith [pow_pos hD0 3]
      omega
    exact Nat.le_of_lt_succ (by rw [Nat.div_lt_iff_lt_mul hD0]; nlinarith)
  let p : ℕ → ℕ → Prop := fun t S => good (16 * t / D) (t % 4096) (S % 4096) (t % 5) (S % 5) = true
  let inner : ℕ → Finset ℕ := fun t =>
    ((Ico (A' - e t / D) (B' - e t / D)).filter (fun S => p t S)).image (fun S => e t + D * S)
  let Fn := (range D).biUnion inner
  have hsub : Fn ⊆ (Ico ((200 + q0) * 16 * D ^ 3) ((200 + q1) * 16 * D ^ 3)).filter (fun n => Q n) := by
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
  -- per-t count of S over one period
  set cS : ℕ → ℕ → ℕ → ℕ := fun τ a t5 =>
    ((range 20480).filter (fun x => good τ a (x % 4096) t5 (x % 5) = true)).card with hcS
  have hper : ∀ (g : ℕ → ℕ), (∀ x, g (x + 20480) = g x) → ∀ s, ∑ i ∈ range 20480, g (s + i) = ∑ i ∈ range 20480, g i :=
    fun g hg s => sum_shift_periodic 20480 g hg s
  have hinner : ∀ t, t < D → (W / 20480) * cS (16 * t / D) (t % 4096) (t % 5) ≤ (inner t).card := by
    intro t ht
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have : D * x = D * y := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left hD0 this)]
    have h1 := he1 t ht
    have hB : B' = A' + W := by
      rw [hA', hB', hW]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      simp only [Nat.add_sub_cancel_left]; ring
    have hlen : B' - e t / D = (A' - e t / D) + W := by omega
    let g : ℕ → ℕ := fun x => if p t x then 1 else 0
    have hg : ∀ x, g (x + 20480) = g x := by
      intro x; simp only [g, p]
      rw [show (x + 20480) % 4096 = x % 4096 by omega, show (x + 20480) % 5 = x % 5 by omega]
    have hlb := sum_lb_periodic 20480 g hg (A' - e t / D) W
    rw [hlen, card_filter_Ico_eq_sum]
    have hc : cS (16 * t / D) (t % 4096) (t % 5) = ∑ i ∈ range 20480, g i := by
      simp only [hcS, Finset.card_filter, g, p]
    rw [hc]; exact hlb
  -- sum over t
  obtain ⟨M, hMdef⟩ : ∃ M, M = D / 16 := ⟨_, rfl⟩
  have hDM : D = M * 16 := by rw [hMdef, hE]; omega
  have hM0 : 0 < M := by rw [hMdef, hE]; omega
  have hsum : (W / 20480) * (M / 20480) * (∑ τ ∈ range 16, ∑ y ∈ range 20480, cS τ (y % 4096) (y % 5))
      ≤ ∑ t ∈ range D, (inner t).card := by
    calc (W / 20480) * (M / 20480) * (∑ τ ∈ range 16, ∑ y ∈ range 20480, cS τ (y % 4096) (y % 5))
        = ∑ τ ∈ range 16, (W / 20480) * ((M / 20480) * ∑ y ∈ range 20480, cS τ (y % 4096) (y % 5)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
      _ ≤ ∑ τ ∈ range 16, (W / 20480) * ∑ i ∈ range M, cS τ ((τ * M + i) % 4096) ((τ * M + i) % 5) := by
          apply Finset.sum_le_sum; intro τ _
          apply Nat.mul_le_mul_left
          let F : ℕ → ℕ := fun y => cS τ (y % 4096) (y % 5)
          have hF : ∀ x, F (x + 20480) = F x := by
            intro x; simp only [F]
            rw [show (x + 20480) % 4096 = x % 4096 by omega, show (x + 20480) % 5 = x % 5 by omega]
          exact sum_lb_periodic 20480 F hF (τ * M) M
      _ = ∑ τ ∈ range 16, ∑ i ∈ range M, (W / 20480) *
            cS (16 * (τ * M + i) / D) ((τ * M + i) % 4096) ((τ * M + i) % 5) := by
          apply Finset.sum_congr rfl; intro τ hτ
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mem_range] at hi
          have : 16 * (τ * M + i) / D = τ := by
            rw [hDM, show 16 * (τ * M + i) = (τ * M + i) * 16 by ring,
              Nat.mul_div_mul_right _ _ (by norm_num : 0 < 16), Nat.add_comm, Nat.add_mul_div_right _ _ hM0,
              Nat.div_eq_of_lt hi, zero_add]
          rw [this]
      _ = ∑ t ∈ range D, (W / 20480) * cS (16 * t / D) (t % 4096) (t % 5) := by
          rw [show range D = range (M * 16) by rw [hDM], sum_bins]
      _ ≤ ∑ t ∈ range D, (inner t).card :=
          Finset.sum_le_sum (fun t ht => hinner t (Finset.mem_range.mp ht))
  rw [← hMdef] at *
  have hmain := Finset.card_le_card hsub
  rw [hcard] at hmain
  exact le_trans hsum hmain

end Tetrahedral

#print axioms Tetrahedral.strip_count5
