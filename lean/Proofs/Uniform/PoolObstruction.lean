import Proofs.Uniform.Narrow99

/-!
# What a fixed prime pool cannot reach

`pool_witness` certifies `n` through `n = Q(k) + (6Q(H) + H·M)` with `H = p·E`, `p` in the pool.
* `equal_centre_forces`: such a certificate forces `n ≡ Q(k) (mod p)`.
* `tet_misses`: for a prime `p ≥ 5`, some residue `c < p` is never `Q(k) mod p`
  (`Q(0) ≡ Q(1) ≡ Q(p−1) ≡ 0`, and `Q` is `p`-periodic mod `p`).
* `pool_defeated`: for a finite set of primes `≥ 5` there are residues `c p` such that no `n` with
  `n ≡ c p (mod p)` for all pool primes has an equal-centre certificate at any scale divisible
  by a pool prime, and every interval of length `≥ ∏ p` contains such an `n`.
* `mixed_mod`: the mixed-centre residual satisfies `r ≡ 4bud (mod h)`: no congruence `n ≡ Q(k)`.
* `survivor_i8 … survivor_i16`: REPORT5 survivor representatives, certified by mixed centres at
  the scale `h = 5D` which the equal-centre rule cannot use there (`n − Q(k) ≢ 0 mod 5`).
-/

namespace Tetrahedral

open Simplex Finset

lemma six_tet_zmod (p y : ℕ) : 6 * (tet y : ZMod p) = (y : ZMod p) ^ 3 - y := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (six_mul_tet_int y)
  push_cast at h; exact h

/-- An equal-centre certificate at scale `H` forces `n ≡ Q(k)` modulo every divisor `p` of `H`. -/
theorem equal_centre_forces (n k H M p : ℕ) (hp : p ∣ H) (hn : n = tet k + (6 * tet H + H * M)) :
    n % p = tet k % p := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have hH : (H : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff H p).mpr hp
  have h6 := six_tet_zmod p H
  rw [hH] at h6
  rw [hn]; push_cast; rw [hH, h6]; ring

lemma tet_period (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) :
    (tet (k + p) : ZMod p) = tet k := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 6 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 6 p).mp (by exact_mod_cast h)
    have hp' : p.Prime := Fact.out
    have := Nat.le_of_dvd (by norm_num) this
    interval_cases p <;> norm_num at *
  apply mul_left_cancel₀ h6
  rw [six_tet_zmod, six_tet_zmod]; push_cast; rw [ZMod.natCast_self]; ring

lemma tet_reduce (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) :
    (tet k : ZMod p) = tet (k % p) := by
  conv_lhs => rw [← Nat.mod_add_div k p]
  induction k / p with
  | zero => simp
  | succ q ih => rw [show k % p + p * (q + 1) = (k % p + p * q) + p by ring, tet_period p h5, ih]

/-- For a prime `p ≥ 5`, some residue mod `p` is not of the form `Q(k)`. -/
theorem tet_misses (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ∃ c < p, ∀ k, tet k % p ≠ c := by
  have := Fact.mk hp
  set img := ((range p).erase 1).image (fun k => tet k % p)
  have hcard : img.card < (range p).card := by
    calc img.card ≤ ((range p).erase 1).card := card_image_le
      _ < (range p).card := card_erase_lt_of_mem (by simp; omega)
  obtain ⟨c, hc, hcn⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, by simpa using hc, fun k hk => hcn ?_⟩
  have hk' : tet (k % p) % p = c := by
    rw [← hk, ← ZMod.natCast_eq_natCast_iff', ← tet_reduce p h5]
  rcases eq_or_ne (k % p) 1 with h1 | h1
  · refine mem_image.mpr ⟨0, by simp; omega, ?_⟩
    rw [← hk', h1]; simp [tet, Nat.choose_eq_zero_of_lt]
  · exact mem_image.mpr ⟨k % p, mem_erase.mpr ⟨h1, mem_range.mpr (Nat.mod_lt k (by omega))⟩, hk'⟩

/-- **Pool obstruction.** For any finite set `P` of primes `≥ 5` there are residues `c p < p`
such that (i) no `n` with `n % p = c p` for all `p ∈ P` has an equal-centre certificate
`n = Q(k) + 6Q(H) + H·M` with some `p ∈ P` dividing `H`, and (ii) every interval
`[a, a + ∏ P)` contains such an `n`. -/
theorem pool_defeated (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    ∃ c : ℕ → ℕ,
      (∀ n, (∀ p ∈ P, n % p = c p) → ∀ p ∈ P, ∀ k H M, p ∣ H → n ≠ tet k + (6 * tet H + H * M)) ∧
      (∀ a, ∃ n, a ≤ n ∧ n < a + ∏ p ∈ P, p ∧ ∀ p ∈ P, n % p = c p) := by
  classical
  let c : ℕ → ℕ := fun p => if h : p.Prime ∧ 5 ≤ p then Classical.choose (tet_misses p h.1 h.2) else 0
  have hc : ∀ p ∈ P, c p < p ∧ ∀ k, tet k % p ≠ c p := by
    intro p hp
    have h := hP p hp
    simp only [c, dif_pos h]
    exact Classical.choose_spec (tet_misses p h.1 h.2)
  refine ⟨c, ?_, ?_⟩
  · intro n hn p hp k H M hpH heq
    exact (hc p hp).2 k (by rw [← hn p hp, equal_centre_forces n k H M p hpH heq])
  · intro a
    have hs : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
    have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq
    obtain ⟨x0, hx0⟩ := Nat.chineseRemainderOfFinset c id P hs pp
    set m := ∏ p ∈ P, p with hm
    have hm0 : 0 < m := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    refine ⟨a + (x0 + m - a % m) % m, by omega, by have := Nat.mod_lt (x0 + m - a % m) hm0; omega, ?_⟩
    intro p hp
    have hpm : p ∣ m := Finset.dvd_prod_of_mem _ hp
    have e1 : a + (x0 + m - a % m) % m ≡ x0 [MOD m] := by
      have ha := Nat.mod_add_div a m
      have hlt := Nat.mod_lt a hm0
      calc a + (x0 + m - a % m) % m ≡ a + (x0 + m - a % m) [MOD m] :=
            Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
        _ = x0 + m * (a / m + 1) := by rw [mul_add]; omega
        _ ≡ x0 [MOD m] := by simp [Nat.ModEq]
    have e2 := (e1.of_dvd hpm).trans (hx0 p hp)
    rw [e2]; exact Nat.mod_eq_of_lt (hc p hp).1

/-- The mixed-centre residual is `4bud` modulo the centre `h`: no condition `n ≡ Q(k) (mod h)`. -/
theorem mixed_mod (h b d y : ℕ) (u : ℤ) :
    ((6 * tet h : ℕ) + (h : ℤ) * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d)
      ≡ 4 * b * u * d [ZMOD h] := by
  have h6 := six_mul_tet_int h
  refine (Int.modEq_iff_dvd).mpr ⟨-(h * h - 1) - (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2), ?_⟩
  push_cast; rw [h6]; ring

/-- Mixed-centre seven-term certificate stated with integer data: `6n = (k³−k) + 6r`. -/
theorem seven_of_mixed (n k h b d y : ℕ) (u : ℤ) (hb : b ≤ h) (hy : y ≤ h)
    (h1 : (u - d).natAbs ≤ h - b) (h3 : (u + d).natAbs ≤ h + b)
    (hpos : 0 ≤ ((h : ℤ) ^ 3 - h) + h * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d)
    (hn : 6 * (n : ℤ) = ((k : ℤ) ^ 3 - k) + 6 * (((h : ℤ) ^ 3 - h)
        + h * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d)) :
    SumOfAtMost 3 7 n := by
  set R : ℤ := ((h : ℤ) ^ 3 - h) + h * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d with hR
  have hk := six_mul_tet_int k
  have hh := six_mul_tet_int h
  have hrR : ((R.toNat : ℕ) : ℤ) = R := Int.toNat_of_nonneg hpos
  have hr : ((R.toNat : ℕ) : ℤ) = 6 * tet h + h * (2 * b ^ 2 + 2 * u ^ 2 + 2 * d ^ 2 + y ^ 2) + 4 * b * u * d := by
    rw [hrR, hR, hh]
  have hnz : (n : ℤ) = tet k + R.toNat := by linarith
  have hn' : n = tet k + R.toNat := by exact_mod_cast hnz
  rw [hn']
  exact seven_of_six_add _ k (six_of_witness _ h b d y u hb hy h1 h3 hr)

lemma tet_mod5 (k : ℕ) : tet k % 5 = 0 ∨ tet k % 5 = 1 ∨ tet k % 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := tet_reduce 5 (le_refl 5) k
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h]
  have : k % 5 < 5 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 5) <;> decide

/-- If `n ≡ 2, 3 (mod 5)`, no equal-centre certificate exists at any scale divisible by `5`. -/
theorem no_equal_centre_mod5 (n : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3) (k H M : ℕ) (h5 : 5 ∣ H) :
    n ≠ tet k + (6 * tet H + H * M) := by
  intro heq
  have := equal_centre_forces n k H M 5 h5 heq
  rcases tet_mod5 k with h | h | h <;> omega

/-- REPORT5 survivor at `i = 8` (`D = 256`, `n ≡ 3 mod 5`): mixed centres at `h = 5D = 1280`,
`k = 1628`, `b = 64`, `d = 2`, `y = 547`, `u = 2`. -/
theorem survivor_i8 : SumOfAtMost 3 7 3209782758 :=
  seven_of_mixed 3209782758 1628 1280 64 2 547 2 (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)

theorem survivor_i8_not_equal (k H M : ℕ) (h5 : 5 ∣ H) : 3209782758 ≠ tet k + (6 * tet H + H * M) :=
  no_equal_centre_mod5 _ (by norm_num) k H M h5

/-- REPORT5 survivor at `i = 10` (`D = 1024`, `n ≡ 3 mod 5`): mixed centres at `h = 5D = 5120`,
`k = 2028`, `b = 2304`, `d = 12`, `y = 2347`, `u = -48`. -/
theorem survivor_i10 : SumOfAtMost 3 7 218188836558 :=
  seven_of_mixed 218188836558 2028 5120 2304 12 2347 (-48) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)

theorem survivor_i10_not_equal (k H M : ℕ) (h5 : 5 ∣ H) : 218188836558 ≠ tet k + (6 * tet H + H * M) :=
  no_equal_centre_mod5 _ (by norm_num) k H M h5

/-- REPORT5 survivor at `i = 12` (`D = 4096`, `n ≡ 3 mod 5`): mixed centres at `h = 5D = 20480`,
`k = 26630`, `b = 6144`, `d = 13`, `y = 5332`, `u = -19`. -/
theorem survivor_i12 : SumOfAtMost 3 7 13865864127523 :=
  seven_of_mixed 13865864127523 26630 20480 6144 13 5332 (-19) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)

theorem survivor_i12_not_equal (k H M : ℕ) (h5 : 5 ∣ H) : 13865864127523 ≠ tet k + (6 * tet H + H * M) :=
  no_equal_centre_mod5 _ (by norm_num) k H M h5

/-- REPORT5 survivor at `i = 16` (`D = 65536`, `n ≡ 2 mod 5`): mixed centres at `h = 5D = 327680`,
`k = 22148`, `b = 180224`, `d = 57`, `y = 5630`, `u = 39`. -/
theorem survivor_i16 : SumOfAtMost 3 7 56483119095205962 :=
  seven_of_mixed 56483119095205962 22148 327680 180224 57 5630 39 (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num)

theorem survivor_i16_not_equal (k H M : ℕ) (h5 : 5 ∣ H) : 56483119095205962 ≠ tet k + (6 * tet H + H * M) :=
  no_equal_centre_mod5 _ (by norm_num) k H M h5

/-- **The narrow pool cannot reach everything.** For every `i ≥ 4800` the band
`[189D³, 207D³ − 5D]`, `D = 2^i`, contains an `n` admitting no equal-centre certificate at any
scale divisible by a prime of `poolN` (the fixed pool of `narrow99`).  Size condition used:
`∏ poolN ≤ 2^(18·800) ≤ 18D³ − 5D`. -/
theorem narrow_pool_defeated (i : ℕ) (hi : 4800 ≤ i) :
    ∃ n, 189 * (2 ^ i) ^ 3 ≤ n ∧ n ≤ 207 * (2 ^ i) ^ 3 - 5 * 2 ^ i ∧
      ∀ p ∈ poolN, ∀ k H M, p ∣ H → n ≠ tet k + (6 * tet H + H * M) := by
  obtain ⟨hlen, hnd, hall⟩ := poolN_ok
  set P := poolN.toFinset with hPdef
  have hPc : P.card = 800 := by rw [hPdef, List.toFinset_card_of_nodup hnd, hlen]
  have hPm : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ 2 ^ 18 := by
    intro p hp
    rw [hPdef, List.mem_toFinset] at hp
    have := List.all_eq_true.mp hall p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    exact ⟨prime_of_check 416 p (by omega) h3, by omega, by norm_num; omega⟩
  obtain ⟨c, hdef, hmeet⟩ := pool_defeated P (fun p hp => ⟨(hPm p hp).1, (hPm p hp).2.1⟩)
  have hprod : ∏ p ∈ P, p ≤ (2 ^ 18) ^ 800 := by
    rw [← hPc]; exact Finset.prod_le_pow_card P id _ (fun p hp => (hPm p hp).2.2)
  set D := 2 ^ i with hD
  have hD3 : (2 ^ 18) ^ 800 ≤ D ^ 3 := by
    rw [hD, ← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD1 : 1 ≤ D := Nat.one_le_two_pow
  have h5 : 5 * D ≤ 17 * D ^ 3 := by have := Nat.le_self_pow (n := 3) (by norm_num) D; omega
  obtain ⟨n, h1, h2, h3⟩ := hmeet (189 * D ^ 3)
  generalize (2 ^ 18) ^ 800 = X at hprod hD3
  generalize ∏ p ∈ P, p = Y at hprod h2
  generalize D ^ 3 = Z at *
  refine ⟨n, h1, by omega, fun p hp k H M hpH => hdef n h3 p (List.mem_toFinset.mpr hp) k H M hpH⟩

end Tetrahedral
