import Proofs.Transition

/-!
# A β-aware reciprocal-sum lemma ("Lemma S")

Let `gcd(a, q) = 1`, `α = a/q + β` with `|β| ≤ 1/(2qM)`, and `Y ≥ 0`. Then

  ∑_{m=1}^{M} min(Y, 1/(2‖mα‖)) ≤ 2(M + q)(1 + log q) + (1 + log M)·2YM/(q(1 + 2YM|β|)).

Unlike the classical bound used in Weyl's inequality, the terms `m ≢ 0 (mod q)` carry no factor
`Y`, and the terms `m ≡ 0 (mod q)` decay with `|β|`. This is what the circle method needs on
wide major arcs (the β-aware Weyl bound and the differenced sum in the diminishing-ranges mean
value).
-/

namespace Weyl

open Finset

lemma nd_le_abs_sub (t : ℝ) (k : ℤ) : nd t ≤ |t - k| := by
  have hf := Int.fract_nonneg t
  have hf1 := Int.fract_lt_one t
  have ht : (⌊t⌋ : ℝ) + Int.fract t = t := Int.floor_add_fract t
  unfold nd
  rcases le_or_gt k ⌊t⌋ with h | h
  · have : (k : ℝ) ≤ ⌊t⌋ := by exact_mod_cast h
    calc min (Int.fract t) (1 - Int.fract t) ≤ Int.fract t := min_le_left _ _
      _ ≤ |t - k| := by rw [abs_of_nonneg (by linarith)]; linarith
  · have : (⌊t⌋ : ℝ) + 1 ≤ k := by exact_mod_cast h
    calc min (Int.fract t) (1 - Int.fract t) ≤ 1 - Int.fract t := min_le_right _ _
      _ ≤ |t - k| := by rw [abs_of_neg (by linarith)]; linarith

/-- `nd` is 1-Lipschitz. -/
lemma nd_le_nd_add (s y : ℝ) : nd s ≤ nd (s + y) + |y| := by
  obtain ⟨k, hk⟩ := nd_eq_abs (s + y)
  calc nd s ≤ |s - k| := nd_le_abs_sub s k
    _ ≤ |s - (s + y)| + |s + y - k| := abs_sub_le _ _ _
    _ = nd (s + y) + |y| := by rw [hk, show s - (s + y) = -y by ring, abs_neg]; ring

lemma F_add_int (M t : ℝ) (k : ℤ) : F M (t + k) = F M t := by
  unfold F; rw [nd_add_int]

/-- `‖a m / q‖ ≥ min(s, q − s)/q` where `s = a m mod q`. -/
lemma nd_frac_ge (a m : ℤ) (q : ℕ) (hq : 0 < q) :
    min (((a * m) % q : ℤ) : ℝ) ((q : ℝ) - ((a * m) % q : ℤ)) / q ≤ nd ((a : ℝ) * m / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  obtain ⟨k, hk⟩ := nd_eq_abs ((a : ℝ) * m / q)
  rw [hk]
  set s := (a * m) % (q : ℤ) with hs
  set j := (a * m) / (q : ℤ) - k
  set z := a * m - k * q
  have hz : z = s + q * j := by
    have := Int.emod_add_mul_ediv (a * m) q
    simp only [z, s, j]; linarith [this]
  have hzr : (a : ℝ) * m / q - k = (z : ℝ) / q := by
    simp only [z]; push_cast; field_simp
  rw [hzr, abs_div, abs_of_pos hqr]
  apply div_le_div_of_nonneg_right _ hqr.le
  have hs0 : 0 ≤ s := Int.emod_nonneg _ hqz.ne'
  have key : s ≤ |z| ∨ (q : ℤ) - s ≤ |z| := by
    rcases le_or_gt 0 j with hj | hj
    · left
      have : 0 ≤ (q : ℤ) * j := mul_nonneg hqz.le hj
      exact le_trans (by linarith) (le_abs_self z)
    · right
      have : (q : ℤ) * j ≤ -q := by nlinarith
      have := neg_abs_le z
      linarith
  rcases key with h | h
  · exact le_trans (min_le_left _ _) (by exact_mod_cast h)
  · exact le_trans (min_le_right _ _) (by exact_mod_cast h)

/-- The residue `a m mod q` as a natural number. -/
def sN (a : ℤ) (q m : ℕ) : ℕ := ((a * m) % (q : ℤ)).toNat

/-- The weight `q / min(s, q − s)` of a nonzero residue (and `0` for `s = 0`). -/
noncomputable def φ (q s : ℕ) : ℝ := if s = 0 then 0 else (q : ℝ) / min (s : ℝ) ((q : ℝ) - s)

lemma sN_cast (a : ℤ) (q m : ℕ) (hq : 0 < q) : (sN a q m : ℤ) = (a * m) % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))

lemma sN_lt (a : ℤ) (q m : ℕ) (hq : 0 < q) : sN a q m < q := by
  have h := sN_cast a q m hq
  have : (a * m) % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
  omega

lemma φ_nonneg (q s : ℕ) (hs : s < q) : 0 ≤ φ q s := by
  unfold φ; split_ifs with h
  · exact le_refl _
  · apply div_nonneg (Nat.cast_nonneg _)
    have : (s : ℝ) < q := by exact_mod_cast hs
    exact le_min (Nat.cast_nonneg _) (by linarith)

/-- **Pointwise bound, `q ∤ m`.** -/
lemma F_le_φ (α : ℝ) (a : ℤ) (q M : ℕ) (hq : 0 < q) (hM : 1 ≤ M)
    (hβ : |α - a / q| ≤ 1 / (2 * q * M)) (Y : ℝ) (m : ℕ) (hm : m ≤ M) (hs : sN a q m ≠ 0) :
    F Y (α * m) ≤ φ q (sN a q m) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc := sN_cast a q m hq
  have hlt := sN_lt a q m hq
  set s := sN a q m
  have hsr : ((a * m % (q : ℤ) : ℤ) : ℝ) = (s : ℝ) := by rw [← hc]; norm_cast
  have h1 := nd_frac_ge a m q hq
  rw [hsr] at h1
  push_cast at h1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
  have hs2 : (s : ℝ) + 1 ≤ q := by exact_mod_cast hlt
  set dd := min (s : ℝ) ((q : ℝ) - s)
  have hdd : 1 ≤ dd := le_min hs1 (by linarith)
  -- `α m = a m / q + β m`
  set β := α - a / q
  have hsplit : α * m = (a : ℝ) * m / q + β * m := by simp only [β]; field_simp; ring
  have hβm : |β * m| ≤ 1 / (2 * q) := by
    rw [abs_mul, Nat.abs_cast]
    have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm
    calc |β| * m ≤ 1 / (2 * q * M) * M := by
          apply mul_le_mul hβ hm' (Nat.cast_nonneg _) (by positivity)
      _ = 1 / (2 * q) := by field_simp
  have h2 := nd_le_nd_add ((a : ℝ) * m / q) (β * m)
  rw [← hsplit] at h2
  have hnd : dd / (2 * q) ≤ nd (α * m) := by
    have : dd / (2 * q) = dd / q - dd / (2 * q) := by ring
    have h3 : 1 / (2 * q) ≤ dd / (2 * q) := by
      apply div_le_div_of_nonneg_right hdd (by positivity)
    linarith
  have hpos : 0 < dd / (2 * q) := by positivity
  have := F_le_of_nd Y (α * m) _ hpos hnd
  unfold φ; rw [if_neg hs]
  calc F Y (α * m) ≤ 1 / (2 * (dd / (2 * q))) := this
    _ = q / dd := by field_simp

/-- `r ↦ a r mod q` permutes `{0, …, q−1}`. -/
lemma sum_φ_perm (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ)) :
    ∑ r ∈ range q, φ q (sN a q r) = ∑ s ∈ range q, φ q s := by
  have hinj : Set.InjOn (sN a q) (range q : Set ℕ) := by
    intro r hr r' hr' he
    simp only [coe_range, Set.mem_Iio] at hr hr'
    have h1 := sN_cast a q r hq
    have h2 := sN_cast a q r' hq
    have hmod : (a * r) % (q : ℤ) = (a * r') % (q : ℤ) := by rw [← h1, ← h2, he]
    have hd : (q : ℤ) ∣ a * r' - a * r := Int.ModEq.dvd hmod
    rw [show a * (r' : ℤ) - a * r = a * ((r' : ℤ) - r) by ring] at hd
    have hd2 : (q : ℤ) ∣ (r' : ℤ) - r := hcop.symm.dvd_of_dvd_mul_left hd
    have : (r' : ℤ) - r = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd2
      rw [abs_lt]; constructor <;> push_cast <;> omega
    omega
  have himg : (range q).image (sN a q) = range q := by
    apply eq_of_subset_of_card_le
    · intro s hs
      simp only [mem_image, mem_range] at hs ⊢
      obtain ⟨r, _, rfl⟩ := hs
      exact sN_lt a q r hq
    · rw [card_image_of_injOn hinj]
  rw [← sum_image hinj, himg]

lemma sN_add_mul (a : ℤ) (q B r : ℕ) (hq : 0 < q) : sN a q (B * q + r) = sN a q r := by
  unfold sN
  congr 1
  push_cast
  rw [show a * ((B : ℤ) * q + r) = a * r + q * (a * B) by ring, Int.add_mul_emod_self_left]

lemma sum_blocks (a : ℤ) (q : ℕ) (hq : 0 < q) (B : ℕ) :
    ∑ m ∈ range (B * q), φ q (sN a q m) = B * ∑ r ∈ range q, φ q (sN a q r) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show (B + 1) * q = B * q + q by ring, sum_range_add, ih]
    simp only [sN_add_mul a q B _ hq]
    push_cast; ring

/-- `∑_{s<q} φ(s) ≤ 2q·(1 + log q)`. -/
lemma sum_φ_le (q : ℕ) (hq : 0 < q) : ∑ s ∈ range q, φ q s ≤ 2 * q * (1 + Real.log q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  -- pointwise: φ(s) ≤ q/s + q/(q − s) for 0 < s < q
  have hpt : ∀ s ∈ range q, φ q s ≤
      (if s = 0 then 0 else (q : ℝ) / s) + (if s = 0 then 0 else (q : ℝ) / ((q - s : ℕ) : ℝ)) := by
    intro s hs
    simp only [mem_range] at hs
    unfold φ
    split_ifs with h
    · simp
    · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hqs : ((q - s : ℕ) : ℝ) = (q : ℝ) - s := by rw [Nat.cast_sub hs.le]
      have hs2 : (s : ℝ) + 1 ≤ q := by exact_mod_cast hs
      rw [hqs]
      rcases le_total (s : ℝ) ((q : ℝ) - s) with hm | hm
      · rw [min_eq_left hm]
        have : 0 ≤ (q : ℝ) / ((q : ℝ) - s) := div_nonneg hqr.le (by linarith)
        linarith
      · rw [min_eq_right hm]
        have : 0 ≤ (q : ℝ) / s := div_nonneg hqr.le (by linarith)
        linarith
  have harm : (harmonic q : ℝ) = ∑ i ∈ range q, 1 / ((i : ℝ) + 1) := by simp [harmonic]
  have hA : ∑ s ∈ range q, (if s = 0 then 0 else (q : ℝ) / s) ≤ q * harmonic q := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [sum_range_succ', harm, mul_sum]
    simp only [Nat.add_one_ne_zero, if_false, if_true, add_zero]
    calc ∑ i ∈ range q', ((q' + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)
        ≤ ∑ i ∈ range (q' + 1), ((q' + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          intro _ _ _; positivity
      _ = _ := by refine sum_congr rfl fun i _ => ?_; push_cast; ring
  have hB : ∑ s ∈ range q, (if s = 0 then 0 else (q : ℝ) / ((q - s : ℕ) : ℝ)) ≤ q * harmonic q := by
    have hrefl := sum_range_reflect (fun s => (if s = 0 then 0 else (q : ℝ) / ((q - s : ℕ) : ℝ))) q
    rw [← hrefl]
    have : ∑ j ∈ range q, (if q - 1 - j = 0 then 0 else (q : ℝ) / ((q - (q - 1 - j) : ℕ) : ℝ)) ≤
        ∑ j ∈ range q, (q : ℝ) / ((j : ℝ) + 1) := by
      apply sum_le_sum; intro j hj
      simp only [mem_range] at hj
      split_ifs with h
      · positivity
      · have : q - (q - 1 - j) = j + 1 := by omega
        rw [this]; push_cast; exact le_refl _
    refine le_trans this (le_of_eq ?_)
    rw [harm, mul_sum]
    refine sum_congr rfl fun s _ => by ring
  have hH := harmonic_le_one_add_log q
  calc ∑ s ∈ range q, φ q s ≤ ∑ s ∈ range q, ((if s = 0 then 0 else (q : ℝ) / s) +
        (if s = 0 then 0 else (q : ℝ) / ((q - s : ℕ) : ℝ))) := sum_le_sum hpt
    _ = _ := sum_add_distrib
    _ ≤ q * harmonic q + q * harmonic q := add_le_add hA hB
    _ ≤ 2 * q * (1 + Real.log q) := by nlinarith

/-- **Lemma S.** If `gcd(a, q) = 1`, `|α − a/q| ≤ 1/(2qM)` and `Y ≥ 0`, then
`∑_{m=1}^{M} F(Y, αm) ≤ 2(M + q)(1 + log q) + (1 + log M)·2YM/(q(1 + 2YM|α − a/q|))`. -/
theorem lemmaS (α : ℝ) (a : ℤ) (q M : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q : ℤ)) (hM : 1 ≤ M)
    (hβ : |α - a / q| ≤ 1 / (2 * q * M)) (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ m ∈ Icc 1 M, F Y (α * m) ≤ 2 * (M + q) * (1 + Real.log q) +
      (1 + Real.log M) * (2 * Y * M / (q * (1 + 2 * Y * M * |α - a / q|))) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set β := α - a / q with hβdef
  rw [← sum_filter_add_sum_filter_not (Icc 1 M) (fun m => q ∣ m)]
  -- Part (i): `q ∤ m`.
  have hI : ∑ m ∈ (Icc 1 M).filter (fun m => ¬ q ∣ m), F Y (α * m) ≤
      2 * (M + q) * (1 + Real.log q) := by
    set B := M / q + 1
    have hsub : (Icc 1 M).filter (fun m => ¬ q ∣ m) ⊆ range (B * q) := by
      intro m hm
      simp only [mem_filter, mem_Icc, mem_range] at hm ⊢
      have := Nat.div_add_mod M q
      have := Nat.mod_lt M hq
      simp only [B]; nlinarith
    have hφ0 : ∀ m, 0 ≤ φ q (sN a q m) := fun m => φ_nonneg q _ (sN_lt a q m hq)
    calc ∑ m ∈ (Icc 1 M).filter (fun m => ¬ q ∣ m), F Y (α * m)
        ≤ ∑ m ∈ (Icc 1 M).filter (fun m => ¬ q ∣ m), φ q (sN a q m) := by
          apply sum_le_sum; intro m hm
          simp only [mem_filter, mem_Icc] at hm
          apply F_le_φ α a q M hq hM hβ Y m hm.1.2
          intro h0
          apply hm.2
          have h1 := sN_cast a q m hq
          rw [h0] at h1
          have : (q : ℤ) ∣ a * m := Int.dvd_of_emod_eq_zero h1.symm
          exact_mod_cast hcop.symm.dvd_of_dvd_mul_left this
      _ ≤ ∑ m ∈ range (B * q), φ q (sN a q m) :=
          sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hφ0 m
      _ = B * ∑ s ∈ range q, φ q s := by rw [sum_blocks a q hq B, sum_φ_perm a q hq hcop]
      _ ≤ ((M : ℝ) / q + 1) * (2 * q * (1 + Real.log q)) := by
          apply mul_le_mul _ (sum_φ_le q hq) (sum_nonneg fun s hs => φ_nonneg q s (by simpa using hs))
            (by positivity)
          simp only [B]; push_cast
          linarith [Nat.cast_div_le (m := M) (n := q) (α := ℝ)]
      _ = 2 * (M + q) * (1 + Real.log q) := by field_simp
  -- Part (ii): `m = kq`.
  have hII : ∑ m ∈ (Icc 1 M).filter (fun m => q ∣ m), F Y (α * m) ≤
      (1 + Real.log M) * (2 * Y * M / (q * (1 + 2 * Y * M * |β|))) := by
    set K := M / q
    set T := 2 * Y * M / (q * (1 + 2 * Y * M * |β|))
    have hden : 0 < (q : ℝ) * (1 + 2 * Y * M * |β|) := by positivity
    have hT : 0 ≤ T := by positivity
    have hsub : (Icc 1 M).filter (fun m => q ∣ m) ⊆ (Icc 1 K).image (fun k => k * q) := by
      intro m hm
      simp only [mem_filter, mem_Icc, mem_image] at hm ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hm
      refine ⟨k, ⟨?_, ?_⟩, by ring⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · simp only [K]; rw [Nat.le_div_iff_mul_le hq]; linarith
    have hinj : Set.InjOn (fun k => k * q) (Icc 1 K : Set ℕ) := by
      intro k _ k' _ h; simp only at h; exact Nat.eq_of_mul_eq_mul_right hq h
    have hF0 : ∀ t, 0 ≤ F Y t := fun t => F_nonneg Y t hY
    -- each term is at most T/k
    have hterm : ∀ k ∈ Icc 1 K, F Y (α * ((k * q : ℕ) : ℝ)) ≤ T / k := by
      intro k hk
      simp only [mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hkq : (k : ℝ) * q ≤ M := by
        have : k * q ≤ M := by
          have := Nat.div_mul_le_self M q; simp only [K] at hk; nlinarith [hk.2]
        exact_mod_cast this
      have hshift : α * ((k * q : ℕ) : ℝ) = (k * q : ℝ) * β + ((a * k : ℤ) : ℝ) := by
        simp only [β]; push_cast; field_simp; ring
      rw [hshift, F_add_int]
      set u : ℝ := k * q
      have hu1 : (1 : ℝ) ≤ u := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        simp only [u]; nlinarith
      set G := F Y (u * β)
      have hGY : G ≤ Y := F_le _ _
      have hG0 : 0 ≤ G := hF0 _
      -- `G·u·2|β| ≤ 1`
      have hGβ : G * u * (2 * |β|) ≤ 1 := by
        rcases eq_or_ne β 0 with h0 | h0
        · rw [h0]; simp
        · have hβ0 : 0 < |β| := abs_pos.mpr h0
          have hsmall : |u * β| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < u)]
            calc u * |β| ≤ M * (1 / (2 * q * M)) :=
                  mul_le_mul hkq hβ (abs_nonneg _) (by linarith)
              _ = 1 / (2 * q) := by field_simp
              _ ≤ 1 / 2 := by
                  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
                  linarith
          have hnd : nd (u * β) = u * |β| := by
            rw [nd_small _ hsmall, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < u)]
          have hpos : 0 < u * |β| := by positivity
          have := F_le_of_nd Y (u * β) (u * |β|) hpos hnd.ge
          calc G * u * (2 * |β|) ≤ 1 / (2 * (u * |β|)) * u * (2 * |β|) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right this (by linarith)
            _ = 1 := by field_simp
      -- combine: G·u·(1 + 2YM|β|) ≤ 2YM
      have hcomb : G * u * (1 + 2 * Y * M * |β|) ≤ 2 * Y * M := by
        have e1 : G * u ≤ Y * M := mul_le_mul hGY hkq (by linarith) hY
        have e2 : G * u * (2 * Y * M * |β|) ≤ Y * M := by
          have : G * u * (2 * Y * M * |β|) = (G * u * (2 * |β|)) * (Y * M) := by ring
          rw [this]
          calc (G * u * (2 * |β|)) * (Y * M) ≤ 1 * (Y * M) :=
                mul_le_mul_of_nonneg_right hGβ (by positivity)
            _ = Y * M := one_mul _
        nlinarith
      have hk0 : (0 : ℝ) < k := by linarith
      rw [le_div_iff₀ hk0]
      simp only [T]
      rw [le_div_iff₀ hden]
      calc G * k * (q * (1 + 2 * Y * M * |β|)) = G * u * (1 + 2 * Y * M * |β|) := by
            simp only [u]; ring
        _ ≤ 2 * Y * M := hcomb
    calc ∑ m ∈ (Icc 1 M).filter (fun m => q ∣ m), F Y (α * m)
        ≤ ∑ m ∈ (Icc 1 K).image (fun k => k * q), F Y (α * m) :=
          sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hF0 _
      _ = ∑ k ∈ Icc 1 K, F Y (α * ((k * q : ℕ) : ℝ)) := sum_image hinj
      _ ≤ ∑ k ∈ Icc 1 K, T / k := sum_le_sum hterm
      _ = T * harmonic K := by
          rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
          refine sum_congr rfl fun k _ => by rw [div_eq_mul_inv]
      _ ≤ T * (1 + Real.log M) := by
          apply mul_le_mul_of_nonneg_left _ hT
          have hH := harmonic_le_one_add_log K
          have : Real.log K ≤ Real.log M := by
            rcases Nat.eq_zero_or_pos K with h | h
            · rw [h]; simp; exact Real.log_nonneg hMr
            · apply Real.log_le_log (by exact_mod_cast h)
              exact_mod_cast Nat.div_le_self M q
          linarith
      _ = (1 + Real.log M) * T := mul_comm _ _
  linarith

end Weyl

#print axioms Weyl.lemmaS
