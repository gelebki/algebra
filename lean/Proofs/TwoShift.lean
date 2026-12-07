import Proofs.DivisorBound
import Proofs.Uniform.Regressions

/-!
# The two-shift lemma (exceptional sets along translates)

`Q(x) = tet x = (x³ − x)/6`.

1. **Fibres are small (`fiber_le_divisors`).** For `2 ≤ a ≤ b`, the identity
   `6(Q(a) + Q(b)) = s(s² − 3ab − 1)` with `s = a + b` shows that `s` divides `6m`, where `m = Q(a) + Q(b)`.
   Given `s` and `m`, the product `ab`, and hence the unordered pair, is determined. So at most `τ(6m)` pairs
   share a sum `m`.
2. **Many distinct sums (`two_shift_count`).** For `P_K = {2 ≤ a ≤ b ≤ K}` and every `j ≥ 1`:
   `|P_K|^j ≤ |{Q(a) + Q(b)}|^j · C_j · (12·Q(K) + 1)`, with `C_j = (j!·2^j)^(2^j)` from `divisor_bound`.
   Since `|P_K| ≍ K²/2` and `Q(K) ≍ K³/6`, there are `≫_j K^(2 − 3/j)` distinct sums, that is
   `X^(2/3 − ε)` for `X ≍ Q(K)`.
3. **Transfer (`exceptional_translates`).** Suppose `n` is not a sum of `s + 2` tetrahedral numbers and
   `2Q(K) ≤ n`. Then the distinct values `n − Q(a) − Q(b)` over `(a, b) ∈ P_K` are all exceptions for
   `s` terms, so `E_s(n) ≥ |{Q(a) + Q(b) : (a, b) ∈ P_K}|`.

So a bound `E_5(X) ≪ X^(2/3 − δ)` would give eventual seven, and `E_4(X) ≪ X^(2/3 − δ)` would give eventual
six. Those bounds are the open input; this file proves the reduction.
-/

namespace Tetrahedral

open Simplex Finset

/-- Pairs `2 ≤ a ≤ b ≤ K`. -/
def PK (K : ℕ) : Finset (ℕ × ℕ) := ((Icc 2 K) ×ˢ (Icc 2 K)).filter (fun p => p.1 ≤ p.2)

/-- Their sums `Q(a) + Q(b)`. -/
def SK (K : ℕ) : Finset ℕ := (PK K).image (fun p => tet p.1 + tet p.2)

lemma six_sum (a b : ℕ) : 6 * ((tet a : ℤ) + tet b) =
    ((a : ℤ) + b) * (((a : ℤ) + b) ^ 2 - 3 * a * b - 1) := by
  have ha := six_mul_tet_int a; have hb := six_mul_tet_int b; linear_combination ha + hb

lemma tet_two_le (a : ℕ) (ha : 2 ≤ a) : 1 ≤ tet a := by
  have h1 := tet_mono' ha
  have h2 : tet 2 = 1 := (by decide)
  omega

/-- The pair is determined by `s = a + b` and the sum. -/
lemma pair_inj (a b a' b' : ℕ) (hab : a ≤ b) (hab' : a' ≤ b') (hs : a + b = a' + b') (hpos : 0 < a + b)
    (hm : tet a + tet b = tet a' + tet b') : a = a' ∧ b = b' := by
  have e1 := six_sum a b; have e2 := six_sum a' b'
  have hm' : ((tet a : ℤ) + tet b) = tet a' + tet b' := by exact_mod_cast hm
  have hsz : (a : ℤ) + b = a' + b' := by exact_mod_cast hs
  have hpz : (0 : ℤ) < a + b := by exact_mod_cast hpos
  have hp : (a : ℤ) * b = a' * b' := by
    have : ((a : ℤ) + b) * (3 * a * b) = ((a : ℤ) + b) * (3 * a' * b') := by
      rw [hsz] at e1 ⊢; nlinarith
    have := mul_left_cancel₀ hpz.ne' this
    linarith
  have hd : ((b : ℤ) - a) ^ 2 = ((b' : ℤ) - a') ^ 2 := by nlinarith
  have hd' : (b : ℤ) - a = b' - a' := by
    have h1 : (0 : ℤ) ≤ b - a := by have : (a : ℤ) ≤ b := by exact_mod_cast hab
                                    linarith
    have h2 : (0 : ℤ) ≤ b' - a' := by have : (a' : ℤ) ≤ b' := by exact_mod_cast hab'
                                      linarith
    nlinarith [sq_nonneg ((b : ℤ) - a - (b' - a')), sq_nonneg ((b : ℤ) - a + (b' - a'))]
  constructor <;> omega

/-- **Fibres are bounded by `τ(6m)`.** -/
lemma fiber_le_divisors (K m : ℕ) :
    ((PK K).filter (fun p => tet p.1 + tet p.2 = m)).card ≤ (Nat.divisors (6 * m)).card := by
  apply card_le_card_of_injOn (fun p => p.1 + p.2)
  · intro p hp
    simp only [PK, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at hp
    obtain ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩, hm⟩ := hp
    have hm1 : 1 ≤ m := by have := tet_two_le _ ha1; omega
    show p.1 + p.2 ∈ ((Nat.divisors (6 * m) : Finset ℕ) : Set ℕ)
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have e := six_sum p.1 p.2
    have hz : (((p.1 + p.2 : ℕ)) : ℤ) ∣ ((6 * m : ℕ) : ℤ) := by
      rw [← hm]; push_cast; rw [e]; exact dvd_mul_right _ _
    exact_mod_cast hz
  · intro p hp q hq hpq
    simp only [PK, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at hp hq
    obtain ⟨⟨⟨⟨ha1, _⟩, _⟩, hab⟩, hm⟩ := hp
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hab'⟩, hm'⟩ := hq
    obtain ⟨h1, h2⟩ := pair_inj p.1 p.2 q.1 q.2 hab hab' hpq (by omega) (by rw [hm, hm'])
    exact Prod.ext h1 h2

/-- **Many distinct two-term sums.** `|P_K|^j ≤ |S_K|^j · C_j · (12 Q(K) + 1)`. -/
theorem two_shift_count (K j : ℕ) (hj : 1 ≤ j) :
    (PK K).card ^ j ≤ (SK K).card ^ j * (((j.factorial * 2 ^ j) ^ 2 ^ j) * (12 * tet K + 1)) := by
  set C := (j.factorial * 2 ^ j) ^ 2 ^ j with hC
  -- a uniform fibre bound D with D^j ≤ C (12 Q(K) + 1)
  set D := (SK K).sup (fun m => (Nat.divisors (6 * m)).card) with hD
  have hfib : ∀ m ∈ SK K, ((PK K).filter (fun p => tet p.1 + tet p.2 = m)).card ≤ D := by
    intro m hm
    refine le_trans (fiber_le_divisors K m) ?_
    rw [hD]
    exact le_sup (f := fun m => (Nat.divisors (6 * m)).card) hm
  have hcard : (PK K).card ≤ D * (SK K).card := card_le_mul_card_image _ _ hfib
  have hDj : D ^ j ≤ C * (12 * tet K + 1) := by
    rw [hD]
    rcases (SK K).eq_empty_or_nonempty with he | hne
    · rw [he, sup_empty, bot_eq_zero, zero_pow (by omega)]; exact Nat.zero_le _
    obtain ⟨m, hm, hmax⟩ := exists_mem_eq_sup _ hne (fun m => (Nat.divisors (6 * m)).card)
    rw [hmax]
    simp only [SK, PK, mem_image, mem_filter, mem_product, mem_Icc] at hm
    obtain ⟨⟨a, b⟩, ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, _⟩, rfl⟩⟩ := hm
    dsimp only at ha1 ha2 hb1 hb2 ⊢
    have h1 := tet_two_le a ha1
    have hbd := Divisor.divisor_bound j (6 * (tet a + tet b)) (by omega)
    have hta := tet_mono' ha2; have htb := tet_mono' hb2
    calc (Nat.divisors (6 * (tet a + tet b))).card ^ j ≤ C * (6 * (tet a + tet b)) := hbd
      _ ≤ C * (12 * tet K + 1) := Nat.mul_le_mul_left _ (by omega)
  calc (PK K).card ^ j ≤ (D * (SK K).card) ^ j := Nat.pow_le_pow_left hcard j
    _ = (SK K).card ^ j * D ^ j := by ring
    _ ≤ (SK K).card ^ j * (C * (12 * tet K + 1)) := Nat.mul_le_mul_left _ hDj

/-- Adding one tetrahedral number raises the term count by one. -/
lemma sumOfAtMost_add_tet (s r k : ℕ) (h : SumOfAtMost 3 s r) : SumOfAtMost 3 (s + 1) (tet k + r) := by
  obtain ⟨l, hl, hent, hsum⟩ := h
  by_cases hk : 2 ≤ k
  · refine ⟨tet k :: l, by simp; omega, ?_, by simp [hsum]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k + 1, by omega, rfl⟩
    · exact hent x hx
  · have : tet k = 0 := by interval_cases k <;> decide
    rw [this, zero_add]; exact ⟨l, by omega, hent, hsum⟩

/-- **Transfer.** If `n` is not a sum of `s + 2`, every `n − Q(a) − Q(b)` (with `Q(a) + Q(b) ≤ n`) is not a
sum of `s`; distinct sums give distinct exceptions, so `E_s(n) ≥ |S_K|` once `2 Q(K) ≤ n`. -/
theorem exceptional_translates (s n K : ℕ) (hn : ¬ SumOfAtMost 3 (s + 2) n) (hK : 2 * tet K ≤ n) :
    (SK K).card ≤ ((range (n + 1)).filter (fun r => ¬ SumOfAtMost 3 s r)).card := by
  classical
  have hle : ∀ m ∈ SK K, m ≤ n := by
    intro m hm
    simp only [SK, PK, mem_image, mem_filter, mem_product, mem_Icc] at hm
    obtain ⟨⟨a, b⟩, ⟨⟨⟨⟨_, ha2⟩, ⟨_, hb2⟩⟩, _⟩, rfl⟩⟩ := hm
    have := tet_mono' ha2; have := tet_mono' hb2; omega
  apply card_le_card_of_injOn (fun m => n - m)
  · intro m hm
    have hm' : m ∈ SK K := hm
    have hab := hle m hm'
    show n - m ∈ (((range (n + 1)).filter (fun r => ¬ SumOfAtMost 3 s r) : Finset ℕ) : Set ℕ)
    rw [Finset.mem_coe, mem_filter, mem_range]
    refine ⟨by omega, fun hr => hn ?_⟩
    obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hm'
    dsimp only at hab hr ⊢
    have h1 := sumOfAtMost_add_tet s _ b hr
    have h2 := sumOfAtMost_add_tet (s + 1) _ a h1
    rwa [show tet a + (tet b + (n - (tet a + tet b))) = n by omega] at h2
  · intro m hm m' hm' he
    have := hle m hm; have := hle m' hm'
    simp only at he; omega

/-! ### The disjoint three-shift lemma

For `L ≥ 2`, ordered pairs `2 ≤ b, c ≤ L` number `(L − 1)²`; each pair sum has at most `2τ(6m)` ordered
preimages. Hence `(L − 1)² ≤ 2·D·|S_L|`, where `D` is the largest `τ(6m)` over the pair sums (`ordered_pairs_le`).
If `2Q(L) < (P+1)(P)/2`, then for `P ≤ a < 2P` the translates `Q(a) + S_L` are pairwise disjoint, because
`Q(a+1) − Q(a) = a(a+1)/2`. So there are exactly `P·|S_L|` distinct sums `Q(a) + Q(b) + Q(c)`
(`three_shift_card`). Transfer: if `n` is not a sum of seven, each of them gives a distinct four-term exception
below `n` (`three_shift_exceptions`). -/

/-- Sums `Q(a) + (Q(b) + Q(c))` with `P ≤ a < 2P` and `2 ≤ b ≤ c ≤ L`. -/
def S3 (P L : ℕ) : Finset ℕ := ((Ico P (2 * P)) ×ˢ (SK L)).image (fun x => tet x.1 + x.2)

lemma tet_succ' (a : ℕ) : tet (a + 1) = tet a + (a + 1).choose 2 := by
  unfold tet; rw [show a + 1 + 1 = (a + 1) + 1 from rfl, Nat.choose_succ_succ', add_comm]

lemma SK_le (L m : ℕ) (hm : m ∈ SK L) : m ≤ 2 * tet L := by
  simp only [SK, PK, mem_image, mem_filter, mem_product, mem_Icc] at hm
  obtain ⟨⟨b, c⟩, ⟨⟨⟨⟨_, hb⟩, ⟨_, hc⟩⟩, _⟩, rfl⟩⟩ := hm
  dsimp only at hb hc ⊢
  have := tet_mono' hb; have := tet_mono' hc; omega

/-- **Exact pair count.** `(L − 1)² ≤ 2·D·|S_L|`, `D = max τ(6m)` over the pair sums. -/
theorem ordered_pairs_le (L : ℕ) :
    (L - 1) ^ 2 ≤ 2 * ((SK L).sup (fun m => (Nat.divisors (6 * m)).card)) * (SK L).card := by
  set D := (SK L).sup (fun m => (Nat.divisors (6 * m)).card)
  -- unordered pairs ≤ D · |S_L|
  have hfib : ∀ m ∈ SK L, ((PK L).filter (fun p => tet p.1 + tet p.2 = m)).card ≤ D :=
    fun m hm => le_trans (fiber_le_divisors L m) (le_sup (f := fun m => (Nat.divisors (6 * m)).card) hm)
  have h1 : (PK L).card ≤ D * (SK L).card := card_le_mul_card_image _ _ hfib
  -- ordered pairs ≤ 2 · unordered pairs
  set B := (Icc 2 L) ×ˢ (Icc 2 L)
  have hB : B.card = (L - 1) ^ 2 := by simp [B, sq]
  have h2 : B.card ≤ 2 * (PK L).card := by
    have := card_le_mul_card_image (f := fun p : ℕ × ℕ => (min p.1 p.2, max p.1 p.2)) B 2 (by
      intro q hq
      calc (B.filter (fun p => (min p.1 p.2, max p.1 p.2) = q)).card
          ≤ ({(q.1, q.2), (q.2, q.1)} : Finset (ℕ × ℕ)).card := by
            apply card_le_card; intro p hp
            simp only [mem_filter, Prod.ext_iff] at hp
            obtain ⟨_, h1, h2⟩ := hp
            simp only [mem_insert, mem_singleton, Prod.ext_iff]
            rcases le_total p.1 p.2 with h | h
            · left; rw [min_eq_left h] at h1; rw [max_eq_right h] at h2; exact ⟨h1, h2⟩
            · right; rw [min_eq_right h] at h1; rw [max_eq_left h] at h2; exact ⟨h2, h1⟩
        _ ≤ 2 := card_le_two)
    refine le_trans this (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro q hq
    simp only [mem_image, B, mem_product, mem_Icc] at hq
    obtain ⟨p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩ := hq
    simp only [PK, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨le_min h1 h3, le_trans (min_le_left _ _) h2⟩, ⟨le_trans h1 (le_max_left _ _), max_le h2 h4⟩⟩,
      min_le_max⟩
  calc (L - 1) ^ 2 = B.card := hB.symm
    _ ≤ 2 * (PK L).card := h2
    _ ≤ 2 * (D * (SK L).card) := Nat.mul_le_mul_left _ h1
    _ = 2 * D * (SK L).card := by ring

/-- **Disjoint translates.** If `2Q(L) < (P+1)P/2`, the sums `Q(a) + m` are all distinct. -/
theorem three_shift_card (P L : ℕ) (hgap : 2 * tet L < (P + 1).choose 2) :
    (S3 P L).card = P * (SK L).card := by
  rw [S3, card_image_of_injOn, card_product, Nat.card_Ico, show 2 * P - P = P by omega]
  intro x hx y hy hxy
  simp only [coe_product, Set.mem_prod, mem_coe, mem_Ico] at hx hy
  simp only at hxy
  have hmx := SK_le L x.2 hx.2; have hmy := SK_le L y.2 hy.2
  -- a < a' forces a jump of at least C(P+1, 2) > 2Q(L)
  have jump : ∀ a a' : ℕ, P ≤ a → a < a' → tet a + (P + 1).choose 2 ≤ tet a' := by
    intro a a' ha haa
    have e := tet_succ' a
    have h1 : (P + 1).choose 2 ≤ (a + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h2 := tet_mono' (show a + 1 ≤ a' by omega)
    omega
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · have := jump x.1 y.1 hx.1.1 h; omega
  · exact Prod.ext h (by rw [h] at hxy; omega)
  · have := jump y.1 x.1 hy.1.1 h; omega

/-- **Transfer to four-term exceptions.** -/
theorem three_shift_exceptions (n P L : ℕ) (hn : ¬ SumOfAtMost 3 7 n)
    (hgap : 2 * tet L < (P + 1).choose 2) (hsize : tet (2 * P) + 2 * tet L ≤ n) :
    P * (SK L).card ≤ ((range (n + 1)).filter (fun r => ¬ SumOfAtMost 3 4 r)).card := by
  classical
  rw [← three_shift_card P L hgap]
  have hle : ∀ x ∈ S3 P L, x ≤ n := by
    intro x hx
    obtain ⟨⟨a, m⟩, hp, rfl⟩ := mem_image.mp hx
    simp only [mem_product, mem_Ico] at hp
    have := SK_le L m hp.2; have := tet_mono' (show a ≤ 2 * P by omega)
    dsimp only; omega
  apply card_le_card_of_injOn (fun x => n - x)
  · intro x hx
    have hx' : x ∈ S3 P L := hx
    have hxn := hle x hx'
    show n - x ∈ (((range (n + 1)).filter (fun r => ¬ SumOfAtMost 3 4 r) : Finset ℕ) : Set ℕ)
    rw [Finset.mem_coe, mem_filter, mem_range]
    refine ⟨by omega, fun hr => hn ?_⟩
    obtain ⟨⟨a, m⟩, hp, rfl⟩ := mem_image.mp hx'
    simp only [mem_product] at hp
    obtain ⟨⟨b, c⟩, _, rfl⟩ := mem_image.mp hp.2
    dsimp only at hxn hr ⊢
    have h1 := sumOfAtMost_add_tet 4 _ c hr
    have h2 := sumOfAtMost_add_tet 5 _ b h1
    have h3 := sumOfAtMost_add_tet 6 _ a h2
    rwa [show tet a + (tet b + (tet c + (n - (tet a + (tet b + tet c))))) = n by omega] at h3
  · intro x hx y hy he
    have := hle x hx; have := hle y hy
    simp only at he; omega

/-- **Asymptotic form.** With `C_j = (j!·2^j)^(2^j)`:
`(L − 1)^(2j) ≤ 2^j · C_j · (12 Q(L) + 1) · |S_L|^j`, so `|S_L| ≫_j L^(2 − 3/j)`, and the three-shift set
has `≫ P · P^((2/3)(2 − 3/j))` elements, i.e. `X^(7/9 − ε)` with `X ≍ P³`. -/
theorem pair_sums_asymp (L j : ℕ) (hj : 1 ≤ j) :
    (L - 1) ^ (2 * j) ≤ 2 ^ j * (((j.factorial * 2 ^ j) ^ 2 ^ j) * (12 * tet L + 1)) * (SK L).card ^ j := by
  set D := (SK L).sup (fun m => (Nat.divisors (6 * m)).card)
  have h := ordered_pairs_le L
  have hDj : D ^ j ≤ (j.factorial * 2 ^ j) ^ 2 ^ j * (12 * tet L + 1) := by
    rcases (SK L).eq_empty_or_nonempty with he | hne
    · simp only [D, he, sup_empty, bot_eq_zero, zero_pow (show j ≠ 0 by omega)]; exact Nat.zero_le _
    obtain ⟨m, hm, hmax⟩ := exists_mem_eq_sup _ hne (fun m => (Nat.divisors (6 * m)).card)
    simp only [D]; rw [hmax]
    have hm2 : 1 ≤ m := by
      obtain ⟨⟨b, c⟩, hp, rfl⟩ := mem_image.mp hm
      simp only [PK, mem_filter, mem_product, mem_Icc] at hp
      have := tet_two_le b hp.1.1.1; dsimp only; omega
    have hbd := Divisor.divisor_bound j (6 * m) (by omega)
    have := SK_le L m hm
    exact le_trans hbd (Nat.mul_le_mul_left _ (by omega))
  calc (L - 1) ^ (2 * j) = ((L - 1) ^ 2) ^ j := by rw [pow_mul]
    _ ≤ (2 * D * (SK L).card) ^ j := Nat.pow_le_pow_left h j
    _ = 2 ^ j * D ^ j * (SK L).card ^ j := by ring
    _ ≤ 2 ^ j * (((j.factorial * 2 ^ j) ^ 2 ^ j) * (12 * tet L + 1)) * (SK L).card ^ j := by
        gcongr

end Tetrahedral
