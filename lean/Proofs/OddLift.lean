import Proofs.SixDyadic

/-!
# Odd singleton lifts

`Q(x) = (x³ − x)/6`.

* **`four_dvd_Q_odd`:** `4 ∣ Q(2u + 1)`. So an odd root of `Q(r) ≡ n (mod 2^ℓ)`, `ℓ ≥ 2`, forces `4 ∣ n`.
* **`three_mul_Q4_sub`:** `3(Q(4v + σ) − Q(4w + σ)) = 4(v − w)(8(v² + vw + w²) + 6σ(v + w) + 1)` for `σ = ±1`. The
  last factor is odd, so `v ↦ Q(4v + σ)/4` permutes `ℤ/2ᵉ`.
* **`odd_lift`:** if `4 ∣ N`, then for each sign `σ = ±1` and each `e` there is `0 ≤ v < 2ᵉ` with
  `2^{e+2} ∣ Q(4v + σ) − N`.
* **`odd_lift_unique`:** if `2^{e+2} ∣ Q(4v + σ) − Q(4w + σ)`, then `2ᵉ ∣ v − w`.
* **`odd_roots_vieta`:** two odd roots of `Q(x) ≡ Q(r₀) (mod 2ᵏ)` (`r₀` even) in different classes mod 4 satisfy
  `p + q ≡ −r₀ (mod 2ᵏ)` (via `odd_root_quadratic`: `2^{k+1} ∣ p² + pr₀ + r₀² − 1`).

So, modulo `g = 2^{e+2}`, there is exactly one root class `r ≡ σ (mod 4)` for each sign.
-/

namespace Weyl

lemma four_dvd_Q_odd (u : ℤ) : (4 : ℤ) ∣ Q (2 * u + 1) := by
  have h := six_Q (2 * u + 1)
  have h3 : 3 * Q (2 * u + 1) = 2 * (u * (u + 1)) * (2 * u + 1) := by
    have : 2 * (3 * Q (2 * u + 1)) = 2 * (2 * (u * (u + 1)) * (2 * u + 1)) := by linear_combination h
    linarith
  have he : Even (u * (u + 1)) := Int.even_mul_succ_self u
  obtain ⟨c, hc⟩ := he
  have : (4 : ℤ) ∣ 3 * Q (2 * u + 1) := ⟨c * (2 * u + 1), by rw [h3, hc]; ring⟩
  exact (IsCoprime.dvd_of_dvd_mul_left (by norm_num : IsCoprime (4 : ℤ) 3) this)

lemma three_mul_Q4_sub (σ v w : ℤ) (hσ : σ ^ 2 = 1) :
    3 * (Q (4 * v + σ) - Q (4 * w + σ)) = 4 * (v - w) * (8 * (v ^ 2 + v * w + w ^ 2) + 6 * σ * (v + w) + 1) := by
  have h1 := six_Q (4 * v + σ); have h2 := six_Q (4 * w + σ)
  have : 6 * (3 * (Q (4 * v + σ) - Q (4 * w + σ))) =
      6 * (4 * (v - w) * (8 * (v ^ 2 + v * w + w ^ 2) + 6 * σ * (v + w) + 1)) := by
    linear_combination 3 * h1 - 3 * h2 + 36 * (v - w) * hσ
  linarith

lemma odd_factor (σ v w : ℤ) : Odd (8 * (v ^ 2 + v * w + w ^ 2) + 6 * σ * (v + w) + 1) :=
  ⟨4 * (v ^ 2 + v * w + w ^ 2) + 3 * σ * (v + w), by ring⟩

/-- **Odd lift: existence.** -/
theorem odd_lift (σ : ℤ) (hσ : σ ^ 2 = 1) (N : ℤ) (hN : (4 : ℤ) ∣ N) :
    ∀ e : ℕ, ∃ v : ℤ, 0 ≤ v ∧ v < 2 ^ e ∧ (2 : ℤ) ^ (e + 2) ∣ Q (4 * v + σ) - N
  | 0 => by
    refine ⟨0, le_refl _, by norm_num, ?_⟩
    have hσ' : σ = 1 ∨ σ = -1 := by
      have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hq : (4 : ℤ) ∣ Q (4 * 0 + σ) := by
      rcases hσ' with rfl | rfl
      · simpa using four_dvd_Q_odd 0
      · simpa using four_dvd_Q_odd (-1)
    simpa using dvd_sub hq hN
  | e + 1 => by
    obtain ⟨v, hv0, hv1, w, hw⟩ := odd_lift σ hσ N hN e
    rcases Int.even_or_odd w with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨v, hv0, by rw [pow_succ]; linarith [pow_pos (show (0 : ℤ) < 2 by norm_num) e], j, ?_⟩
      rw [hw, hj]; ring
    · refine ⟨v + 2 ^ e, by positivity, by rw [pow_succ]; linarith, ?_⟩
      have hd := three_mul_Q4_sub σ (v + 2 ^ e) v hσ
      obtain ⟨c, hc⟩ := odd_factor σ (v + 2 ^ e) v
      have key : (2 : ℤ) ^ (e + 1 + 2) ∣ (Q (4 * (v + 2 ^ e) + σ) - N) * 3 := by
        refine ⟨c + 3 * j + 2, ?_⟩
        have : (Q (4 * (v + 2 ^ e) + σ) - N) * 3 =
            3 * (Q (4 * (v + 2 ^ e) + σ) - Q (4 * v + σ)) + 3 * (Q (4 * v + σ) - N) := by ring
        rw [this, hd, hc, hw, hj]; ring
      exact (coprime_pow_two_three (e + 1 + 2)).dvd_of_dvd_mul_right key

/-- **Odd lift: uniqueness modulo `2ᵉ` in `v`** (i.e. modulo `2^{e+2}` in `r = 4v + σ`). -/
theorem odd_lift_unique (σ : ℤ) (hσ : σ ^ 2 = 1) (e : ℕ) (v w : ℤ)
    (h : (2 : ℤ) ^ (e + 2) ∣ Q (4 * v + σ) - Q (4 * w + σ)) : (2 : ℤ) ^ e ∣ v - w := by
  have h3 : (2 : ℤ) ^ (e + 2) ∣ 4 * (v - w) * (8 * (v ^ 2 + v * w + w ^ 2) + 6 * σ * (v + w) + 1) := by
    rw [← three_mul_Q4_sub σ v w hσ]; exact Dvd.dvd.mul_left h 3
  have hcop : IsCoprime ((2 : ℤ) ^ e) (8 * (v ^ 2 + v * w + w ^ 2) + 6 * σ * (v + w) + 1) := by
    apply IsCoprime.pow_left
    obtain ⟨c, hc⟩ := odd_factor σ v w
    exact ⟨-c, 1, by rw [hc]; ring⟩
  have h4 : (2 : ℤ) ^ e ∣ (v - w) * (8 * (v ^ 2 + v * w + w ^ 2) + 6 * σ * (v + w) + 1) := by
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, by
      have : (2 : ℤ) ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
      rw [this] at hq; linarith [hq]⟩
  exact hcop.dvd_of_dvd_mul_right h4

/-- `Q(p) ≡ Q(r₀) (mod 2ᵏ)` with `p` odd, `r₀` even forces `2^{k+1} ∣ p² + p r₀ + r₀² − 1`. -/
lemma odd_root_quadratic (k : ℕ) (r0 p : ℤ) (hr0 : Even r0) (hp : Odd p)
    (h : (2 : ℤ) ^ k ∣ Q p - Q r0) : (2 : ℤ) ^ (k + 1) ∣ p ^ 2 + p * r0 + r0 ^ 2 - 1 := by
  have h6 : 6 * (Q p - Q r0) = (p - r0) * (p ^ 2 + p * r0 + r0 ^ 2 - 1) := by
    have h1 := six_Q p; have h2 := six_Q r0; linear_combination h1 - h2
  have hd : (2 : ℤ) ^ (k + 1) ∣ (p - r0) * (p ^ 2 + p * r0 + r0 ^ 2 - 1) := by
    rw [← h6]; obtain ⟨c, hc⟩ := h; exact ⟨3 * c, by rw [hc, pow_succ]; ring⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) (p - r0) := by
    apply IsCoprime.pow_left
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hr0
    exact ⟨-(a - b), 1, by rw [ha, hb]; ring⟩
  exact hcop.dvd_of_dvd_mul_left hd

/-- **Vieta for the two odd roots.** If `p, q` are odd roots of `Q(x) ≡ Q(r₀) (mod 2ᵏ)` (`r₀` even) in
different classes mod 4, then `p + q ≡ −r₀ (mod 2ᵏ)`. -/
theorem odd_roots_vieta (k : ℕ) (r0 p q c : ℤ) (hr0 : Even r0) (hp : Odd p) (hq : Odd q)
    (hpq : p - q = 4 * c + 2)
    (h1 : (2 : ℤ) ^ k ∣ Q p - Q r0) (h2 : (2 : ℤ) ^ k ∣ Q q - Q r0) : (2 : ℤ) ^ k ∣ p + q + r0 := by
  have f1 := odd_root_quadratic k r0 p hr0 hp h1
  have f2 := odd_root_quadratic k r0 q hr0 hq h2
  have hd : (2 : ℤ) ^ (k + 1) ∣ 2 * ((2 * c + 1) * (p + q + r0)) := by
    have : 2 * ((2 * c + 1) * (p + q + r0)) =
        (p ^ 2 + p * r0 + r0 ^ 2 - 1) - (q ^ 2 + q * r0 + r0 ^ 2 - 1) := by
      have : p = q + 4 * c + 2 := by linarith
      subst this; ring
    rw [this]; exact dvd_sub f1 f2
  have hd' : (2 : ℤ) ^ k ∣ (2 * c + 1) * (p + q + r0) := by
    obtain ⟨m, hm⟩ := hd
    exact ⟨m, by rw [pow_succ] at hm; linarith⟩
  have hcop : IsCoprime ((2 : ℤ) ^ k) (2 * c + 1) := by
    apply IsCoprime.pow_left; exact ⟨-c, 1, by ring⟩
  exact hcop.dvd_of_dvd_mul_left hd'

end Weyl
