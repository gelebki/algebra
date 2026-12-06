import Proofs.Uniform.DyadicSelect

/-!
# Exact counting for a strip of the band

`D = 2^l` (`l ≥ 14`).  Every `n` in the strip range `[(200+q₀)·16D³, (200+q₁)·16D³)` written as
`n = tet(2t) + D·S` with `t < D` (unique: the dyadic selector).  For each `t` the admissible `S` form a run of
`(q₁-q₀)·16D²` consecutive integers; each θ-bin `τ` (`τD ≤ 16t < (τ+1)D`) holds `D/16` consecutive `t`.  Hence a
predicate `good τ (t mod 1024) (S mod 1024)` that implies seven-representability gives
`(q₁-q₀)·D³·C ≤ 2^20·#{seven in strip}` with `C = Σ_τ Σ_a #{b < 1024 : good τ a b}`.
-/

namespace Tetrahedral

open Simplex Finset

lemma sum_shift_periodic (N : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f (x + N) = f x) (s : ℕ) :
    ∑ i ∈ range N, f (s + i) = ∑ i ∈ range N, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => f (s + i)) N
    have h2 := Finset.sum_range_succ' (fun i => f (s + i)) N
    have e : ∑ i ∈ range N, f (s + 1 + i) = ∑ i ∈ range N, f (s + (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by rw [add_assoc, add_comm 1 i])
    rw [e]; simp only [add_zero] at h2; rw [hf] at h1; omega

lemma sum_block_periodic (N : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f (x + N) = f x) (s k : ℕ) :
    ∑ i ∈ range (N * k), f (s + i) = k * ∑ i ∈ range N, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have e : ∑ x ∈ range N, f (s + (N * k + x)) = ∑ x ∈ range N, f ((s + N * k) + x) :=
      Finset.sum_congr rfl (fun i _ => by rw [add_assoc])
    rw [e, sum_shift_periodic N f hf]; ring

lemma card_filter_Ico_eq_sum (p : ℕ → Prop) [DecidablePred p] (s M : ℕ) :
    ((Ico s (s + M)).filter p).card = ∑ i ∈ range M, if p (s + i) then 1 else 0 := by
  rw [Finset.card_filter, Finset.sum_Ico_eq_sum_range]; simp

/-- Bins: a sum over `t < 16M` regrouped by `τ = t / M`. -/
lemma sum_bins (M : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ range (M * 16), F t = ∑ τ ∈ range 16, ∑ i ∈ range M, F (τ * M + i) := by
  have : ∀ k, ∑ t ∈ range (M * k), F t = ∑ τ ∈ range k, ∑ i ∈ range M, F (τ * M + i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1; exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm M k])
  exact this 16

/-- **Strip counting lemma.** -/
theorem strip_count (l q0 q1 : ℕ) (hl : 14 ≤ l) (hq : q0 ≤ q1) (good : ℕ → ℕ → ℕ → Bool)
    (hs : ∀ t S, t < 2 ^ l → (200 + q0) * 16 * (2 ^ l) ^ 3 ≤ tet (2 * t) + 2 ^ l * S →
      tet (2 * t) + 2 ^ l * S < (200 + q1) * 16 * (2 ^ l) ^ 3 →
      good (16 * t / 2 ^ l) (t % 1024) (S % 1024) = true → SumOfAtMost 3 7 (tet (2 * t) + 2 ^ l * S)) :
    (q1 - q0) * (2 ^ l) ^ 3 * (∑ τ ∈ range 16, ∑ a ∈ range 1024, ((range 1024).filter (fun b => good τ a b = true)).card)
      ≤ 2 ^ 20 * ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
          (fun n => SumOfAtMost 3 7 n)).card := by
  classical
  set D := 2 ^ l with hDdef
  obtain ⟨E, hE⟩ : ∃ E, D = 16384 * E := ⟨2 ^ (l - 14), by
    rw [hDdef, show (16384 : ℕ) = 2 ^ 14 by norm_num, ← pow_add]; congr 1; omega⟩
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
  let p : ℕ → ℕ → Prop := fun t S => good (16 * t / D) (t % 1024) (S % 1024) = true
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
  set cb : ℕ → ℕ → ℕ := fun τ a => ((range 1024).filter (fun b => good τ a b = true)).card with hcb
  have hinner : ∀ t, t < D → (inner t).card = ((q1 - q0) * 4194304 * E * E) * cb (16 * t / D) (t % 1024) := by
    intro t ht
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have : D * x = D * y := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left hD0 this)]
    have h1 := he1 t ht
    have hB : B' = A' + 1024 * ((q1 - q0) * 4194304 * E * E) := by
      rw [hA', hB', hE]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      simp only [Nat.add_sub_cancel_left]; ring
    have hlen : B' - e t / D = (A' - e t / D) + 1024 * ((q1 - q0) * 4194304 * E * E) := by omega
    have hper := sum_block_periodic 1024 (fun x => if p t x then 1 else 0)
      (fun x => by simp only [p, Nat.add_mod_right]) (A' - e t / D) ((q1 - q0) * 4194304 * E * E)
    rw [hlen, card_filter_Ico_eq_sum, hper, hcb]
    simp only [Finset.card_filter]
    refine congrArg (fun x => (q1 - q0) * 4194304 * E * E * x) (Finset.sum_congr rfl ?_)
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [p, Nat.mod_eq_of_lt hi]
  have hsum : ∑ t ∈ range D, (inner t).card
      = ((q1 - q0) * 4194304 * E * E) * E * ∑ τ ∈ range 16, ∑ a ∈ range 1024, cb τ a := by
    rw [Finset.sum_congr rfl (fun t ht => hinner t (Finset.mem_range.mp ht))]
    have hτeq : ∀ τ ∈ range 16, ∑ i ∈ range (1024 * E),
        cb (16 * (τ * (1024 * E) + i) / (1024 * E * 16)) ((τ * (1024 * E) + i) % 1024)
        = E * ∑ a ∈ range 1024, cb τ a := by
      intro τ _
      have hb : ∀ i ∈ range (1024 * E), cb (16 * (τ * (1024 * E) + i) / (1024 * E * 16)) ((τ * (1024 * E) + i) % 1024)
          = cb τ ((τ * (1024 * E) + i) % 1024) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hE0 : 0 < 1024 * E := by omega
        have : 16 * (τ * (1024 * E) + i) / (1024 * E * 16) = τ := by
          rw [show 16 * (τ * (1024 * E) + i) = (τ * (1024 * E) + i) * 16 by ring,
            Nat.mul_div_mul_right _ _ (by norm_num : 0 < 16), Nat.add_comm, Nat.add_mul_div_right _ _ hE0,
            Nat.div_eq_of_lt hi, zero_add]
        rw [this]
      rw [Finset.sum_congr rfl hb]
      have h := sum_block_periodic 1024 (fun x => cb τ (x % 1024)) (fun x => by simp) (τ * (1024 * E)) E
      rw [h]
      exact congrArg (fun x => E * x) <| Finset.sum_congr rfl (fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)])
    rw [← Finset.mul_sum, show D = (1024 * E) * 16 by rw [hE]; ring, sum_bins, Finset.sum_congr rfl hτeq,
      ← Finset.mul_sum]
    ring
  have hmain := Finset.card_le_card hsub
  rw [hcard, hsum] at hmain
  have hD3 : D ^ 3 = 2 ^ 20 * (4194304 * E ^ 3) := by rw [hE]; ring
  calc (q1 - q0) * D ^ 3 * (∑ τ ∈ range 16, ∑ a ∈ range 1024, cb τ a)
      = 2 ^ 20 * ((q1 - q0) * 4194304 * E * E * E * ∑ τ ∈ range 16, ∑ a ∈ range 1024, cb τ a) := by
        rw [hD3]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmain

end Tetrahedral
