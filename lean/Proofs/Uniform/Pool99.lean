import Proofs.Uniform.PoolCore
import Proofs.Uniform.SecondMoment

/-!
# 99% from a certified prime pool

`pool99`: for `B` (`8 ∣ B`), `E = 2^e` (`8 ∣ E`), `D = BE`, an interval `[lo, hi]` inside
`[189D³, 207D³ − 5D]`, `N = hi + 1 − lo`, `M = ⌊N/(8E)⌋` and a pool `P` of primes in `[19B/4, 21B/4]`, all `≤ U ≤ M`:
if `99·C·(M+1) ≤ 100·A²` (`A = tL(M−U)`, `C` as in `pool_second_moment`, `t = |P|`, `L = 5B/8`), then
`99·N ≤ 100·#{n ∈ [lo, hi] : n is a sum of at most seven tetrahedral numbers}`.
Rows `n = lo + ρ + 8E·r` (`ρ < 8E`, `r < M`) have a fixed root `v` and `S = S₀ + 8r`.
-/

namespace Tetrahedral

open Simplex Finset

theorem pool99 (B E e lo hi U : ℕ) (P : Finset ℕ) (hB : 8 ∣ B) (hB0 : 0 < B) (hE : E = 2 ^ e) (hE8 : 8 ∣ E)
    (hlo : 189 * (B * E) ^ 3 ≤ lo) (hhi : hi + 5 * (B * E) ≤ 207 * (B * E) ^ 3) (hlh : lo ≤ hi + 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 19 * B ≤ 4 * p ∧ 4 * p ≤ 21 * B ∧ p ≤ U) (hPne : 0 < P.card)
    (hMU : U ≤ (hi + 1 - lo) / (8 * E))
    (hnum : 99 * ((((hi + 1 - lo) / (8 * E)) * (P.card * (5 * B / 8)) * (U + (P.card - 1) * (5 * B / 8)) +
        U ^ 2 * (P.card * (5 * B / 8) + P.card * (P.card - 1) * (5 * B / 8) ^ 2)) * ((hi + 1 - lo) / (8 * E) + 1)) ≤
      100 * (P.card * (5 * B / 8) * ((hi + 1 - lo) / (8 * E) - U)) ^ 2) :
    99 * (hi + 1 - lo) ≤ 100 * ((Icc lo hi).filter (fun n => SumOfAtMost 3 7 n)).card := by
  classical
  have hE0 : 0 < E := by rw [hE]; positivity
  set M := (hi + 1 - lo) / (8 * E) with hM
  set L := 5 * B / 8 with hL
  set t := P.card with ht
  set C := M * (t * L) * (U + (t - 1) * L) + U ^ 2 * (t * L + t * (t - 1) * L ^ 2) with hC
  have hP2 : ∀ p ∈ P, p ≠ 2 := by
    intro p hp h; obtain ⟨_, h1, _⟩ := hP p hp; obtain ⟨b, rfl⟩ := hB; omega
  -- per row
  have hrow : ∀ ρ < 8 * E, 99 * (M + 1) ≤ 100 * ((range M).filter (fun r => SumOfAtMost 3 7 (lo + ρ + 8 * E * r))).card := by
    intro ρ hρ
    obtain ⟨v, hvE, hvmod⟩ := exists_tet_two_mod e (lo + ρ)
    rw [← hE] at hvE hvmod
    have hQv : tet (2 * v) < lo := by
      have := tet_two_lt v E hvE
      have hE3 : E ^ 3 ≤ (B * E) ^ 3 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left E hB0) 3
      omega
    have hdv0 : E ∣ lo + ρ - tet (2 * v) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hvmod.symm)
    set S0 := (lo + ρ - tet (2 * v)) / E with hS0
    have hsplit : ∀ r, lo + ρ + 8 * E * r - tet (2 * v) = (lo + ρ - tet (2 * v)) + E * (8 * r) := by
      intro r
      have h1 : tet (2 * v) ≤ lo + ρ := by omega
      have h2 : 8 * E * r = E * (8 * r) := by ring
      omega
    have hSr : ∀ r, (lo + ρ + 8 * E * r - tet (2 * v)) / E = S0 + 8 * r := by
      intro r; rw [hsplit r, Nat.add_mul_div_left _ _ hE0]
    have hdvr : ∀ r, E ∣ lo + ρ + 8 * E * r - tet (2 * v) := by
      intro r; rw [hsplit r]; exact dvd_add hdv0 (dvd_mul_right _ _)
    have hwin : ∀ r < M, lo + ρ + 8 * E * r ≤ hi := by
      intro r hr
      have h1 : 8 * E * (r + 1) ≤ 8 * E * M := Nat.mul_le_mul_left _ hr
      have h2 : 8 * E * M ≤ hi + 1 - lo := by rw [hM]; exact Nat.mul_div_le _ _
      have h3 : 8 * E * (r + 1) = 8 * E * r + 8 * E := by ring
      omega
    -- residue sets
    have hex : ∀ p ∈ P, ∃ R : Finset ℕ, R ⊆ range p ∧ R.card = L ∧ ∀ n, 189 * (B * E) ^ 3 ≤ n →
        n + 5 * (B * E) ≤ 207 * (B * E) ^ 3 → tet (2 * v) ≤ n → E ∣ n - tet (2 * v) →
        (n - tet (2 * v)) / E % 8 = S0 % 8 → (n - tet (2 * v)) / E % p ∈ R → SumOfAtMost 3 7 n := by
      intro p hp
      obtain ⟨hpp, h1, h2, _⟩ := hP p hp
      exact pool_row B E e p v (S0 % 8) hB hE hE8 hpp (hP2 p hp) h1 h2 hvE (Nat.mod_lt _ (by norm_num))
    choose! Rf hRf using hex
    have hsm := pool_second_moment M S0 U L P (fun p hp => ⟨(hP p hp).1, hP2 p hp, (hP p hp).2.2.2⟩) Rf
      (fun p hp => ⟨(hRf p hp).1, (hRf p hp).2.1⟩) (fun r => SumOfAtMost 3 7 (lo + ρ + 8 * E * r))
      (by
        intro p hp r hr hmem
        have hn := hwin r hr
        apply (hRf p hp).2.2 (lo + ρ + 8 * E * r) (by omega) (by omega) (by omega) (hdvr r)
        · rw [hSr r]; omega
        · rw [hSr r]; exact hmem)
      hMU
    set cnt := ((range M).filter (fun r => SumOfAtMost 3 7 (lo + ρ + 8 * E * r))).card
    have hU0 : 0 < U := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hPne
      have := (hP p hp).1.two_le; have := (hP p hp).2.2.2; omega
    have hL0 : 0 < L := by rw [hL]; obtain ⟨b, rfl⟩ := hB; omega
    have hC0 : 0 < C := by
      have : 0 < U ^ 2 * (t * L + t * (t - 1) * L ^ 2) := Nat.mul_pos (by positivity) (by
        have : 0 < t * L := Nat.mul_pos hPne hL0
        omega)
      rw [hC]; omega
    have h1 : 99 * C * (M + 1) ≤ 100 * (t * L * (M - U)) ^ 2 := by rw [mul_assoc]; exact hnum
    have h2 : 100 * (t * L * (M - U)) ^ 2 ≤ 100 * (C * cnt) := Nat.mul_le_mul_left _ hsm
    have h3 : C * (99 * (M + 1)) ≤ C * (100 * cnt) := by
      calc C * (99 * (M + 1)) = 99 * C * (M + 1) := by ring
        _ ≤ 100 * (C * cnt) := h1.trans h2
        _ = C * (100 * cnt) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hC0
  -- sum over rows
  let nf : ℕ × ℕ → ℕ := fun x => lo + x.1 + 8 * E * x.2
  let T := (range (8 * E) ×ˢ range M).filter (fun x => SumOfAtMost 3 7 (nf x))
  have hTcard : T.card = ∑ ρ ∈ range (8 * E), ((range M).filter (fun r => SumOfAtMost 3 7 (lo + ρ + 8 * E * r))).card := by
    simp only [T]; rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro ρ _; rw [Finset.card_filter]
  have hinj : Set.InjOn nf T := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hx hy
    simp only [nf] at hxy
    have h1 : x.1 + 8 * E * x.2 = y.1 + 8 * E * y.2 := by omega
    have e1 := congrArg (· % (8 * E)) h1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1] at e1
    have e2 : x.2 = y.2 := by
      rw [e1] at h1; exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h1)
    exact Prod.ext e1 e2
  have hsub : T.image nf ⊆ (Icc lo hi).filter (fun n => SumOfAtMost 3 7 n) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simp only [nf]; omega, ?_⟩, hx.2⟩
    have h1 : 8 * E * (x.2 + 1) ≤ 8 * E * M := Nat.mul_le_mul_left _ hx.1.2
    have h2 : 8 * E * M ≤ hi + 1 - lo := by rw [hM]; exact Nat.mul_div_le _ _
    have h3 : 8 * E * (x.2 + 1) = 8 * E * x.2 + 8 * E := by ring
    have := hx.1.1
    simp only [nf]; omega
  have hN : hi + 1 - lo < 8 * E * (M + 1) := by
    have := Nat.div_add_mod (hi + 1 - lo) (8 * E); have := Nat.mod_lt (hi + 1 - lo) (by omega : 0 < 8 * E)
    have h3 : 8 * E * (M + 1) = 8 * E * M + 8 * E := by ring
    rw [← hM] at *; omega
  calc 99 * (hi + 1 - lo) ≤ 99 * (8 * E * (M + 1)) := by omega
    _ = ∑ _ρ ∈ range (8 * E), 99 * (M + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    _ ≤ ∑ ρ ∈ range (8 * E), 100 * ((range M).filter (fun r => SumOfAtMost 3 7 (lo + ρ + 8 * E * r))).card :=
        Finset.sum_le_sum (fun ρ hρ => hrow ρ (Finset.mem_range.mp hρ))
    _ = 100 * T.card := by rw [hTcard, Finset.mul_sum]
    _ = 100 * (T.image nf).card := by rw [Finset.card_image_of_injOn hinj]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

end Tetrahedral

#print axioms Tetrahedral.pool99
