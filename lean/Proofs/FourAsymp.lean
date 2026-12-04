import Proofs.FourParams

/-!
# Almost-all-4: the error terms are `O(w^a)`, `w = t^{1/600}`

Pure real-variable bounds for the two parts of the right-hand side of `err_explicit` at the
parameters `a₁ = t¹⁰+1`, `a₂ = 2t¹⁰`, `R = t⁸`, `Λ = t⁹`, `Λ₀ = t`, `H = 6t⁴`, `L = t³F`,
`N = 32t³⁰F`, written in terms of `w` with `t = w⁶⁰⁰`.
-/

set_option linter.mathlibStandardSet false

namespace Weyl

set_option maxRecDepth 2000000

open Finset

lemma Bd.mul_inv {w c x y k : ℝ} {b d : ℕ} (hw : 1 ≤ w) (h : Bd w c (b + d) x) (hy0 : 0 ≤ y)
    (hy : y * w ^ d ≤ k) : Bd w (c * k) b (x * y) := by
  have hc := Bd.c_nonneg (by linarith) h
  refine ⟨mul_nonneg h.1 hy0, ?_⟩
  calc x * y ≤ c * w ^ (b + d) * y := mul_le_mul_of_nonneg_right h.2 hy0
    _ = c * w ^ b * (y * w ^ d) := by ring
    _ ≤ c * w ^ b * k := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = c * k * w ^ b := by ring

lemma Bd.cw {w : ℝ} (hw : 0 ≤ w) (k : ℝ) (hk : 0 ≤ k) (a : ℕ) : Bd w k a (k * w ^ a) :=
  ⟨by positivity, le_rfl⟩

lemma one_le_wpow {w : ℝ} (hw : 1 ≤ w) (a : ℕ) : 1 ≤ w ^ a := one_le_pow₀ hw

set_option maxHeartbeats 1000000 in
/-- The first (minor-arc × Theorem A) part. -/
lemma T1_bd (K cJ cB : ℝ) : ∃ M : ℝ, ∀ (w Y H HY R J D D' B : ℝ), 1 ≤ w → 1 ≤ K →
    Y = w ^ 6000 → H = 6 * w ^ 2400 → HY = 6 * w ^ 8400 → R = w ^ 4800 →
    Bd w cJ 9624 J → Bd w (10 * K) 20 D → Bd w (3 * K) 24 D' → Bd w cB (2 * 9311) B →
    Bd w M 24946 (4 * Real.sqrt B * (Y * J + Real.sqrt (J *
      (2 * H * (2 * H * Y + 4 * D * (6 * HY * (1 + Real.log (2 * HY)))) * J +
        8 * H * D * (1 + Real.log HY) * (1 + 2 * Real.log (1 + Y)) *
          (2 * HY * J + D' * R ^ 4))))) :=
  ⟨_, fun w Y H HY R J D D' B hw hK hY hH hHY hR hJ hD hD' hB => by
    subst hY hH hHY hR
    have hw0 : 0 ≤ w := by linarith
    have bY := Bd.wpow hw0 6000
    have bH := Bd.cw hw0 6 (by norm_num) 2400
    have bHY := Bd.cw hw0 6 (by norm_num) 8400
    have h2H := Bd.cmul hw 2 (by norm_num) bH
    have h2HY := Bd.mul hw h2H bY
    have p1 := one_le_wpow hw 8400
    have p2 := one_le_wpow hw 6000
    have hl1 := Bd_log (2 * (6 * w ^ 8400)) 12 w 8400 (by linarith) (le_of_eq (by ring))
      (by norm_num) hw
    have hl2 := Bd_log (6 * w ^ 8400) 6 w 8400 (by linarith) le_rfl (by norm_num) hw
    have hl3 := Bd_log (1 + w ^ 6000) 2 w 6000 (by linarith) (by linarith) (by norm_num) hw
    have hl3' : Bd w (2 * (2 + (6000 : ℕ) + 1)) 1 (1 + 2 * Real.log (1 + w ^ 6000)) := by
      have := Bd.cmul hw 2 (by norm_num) hl3
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 1 + w ^ 6000 by linarith)
      exact Bd.le this (by linarith) (by linarith)
    have a1 := Bd.mul hw (Bd.cmul hw 6 (by norm_num) bHY) hl1
    have a2 := Bd.mul hw (Bd.cmul hw 4 (by norm_num) hD) a1
    have a3 := Bd.mul hw (Bd.mul hw h2H (Bd.add hw h2HY a2)) hJ
    have b1 := Bd.mul hw (Bd.mul hw (Bd.mul hw (Bd.mul hw (Bd.cmul hw 8 (by norm_num) bH) hD) hl2) hl3')
      (Bd.add hw (Bd.mul hw (Bd.cmul hw 2 (by norm_num) bHY) hJ)
        (Bd.mul hw hD' (Bd.pow hw (Bd.wpow hw0 4800) 4)))
    have c1 := Bd.mul hw hJ (Bd.add hw a3 b1)
    have c2 := Bd.sqrt hw (Bd.mono hw (show _ ≤ 2 * 15635 by norm_num) c1)
    have c3 := Bd.add hw (Bd.mul hw bY hJ) c2
    have c4 := Bd.mul hw (Bd.cmul hw 4 (by norm_num) (Bd.sqrt hw hB)) c3
    exact Bd.mono hw (by norm_num) c4⟩

set_option maxHeartbeats 1000000 in
/-- The minor-arc constant `BminA (2t¹⁰) t⁹ D`. -/
lemma B_bd (K : ℝ) : ∃ M : ℝ, ∀ (w P La D : ℝ), 1 ≤ w → 1 ≤ K →
    P = 2 * w ^ 6000 → La = w ^ 5400 → Bd w (10 * K) 20 D →
    Bd w M (2 * 9311) ((2 * P + 1) * ((4 * P + 2) * P + 4 * D * (6 * P ^ 2 *
      (1 + Real.log (2 * P ^ 2)) + (1 + Real.log (P ^ 2)) * (2 * P ^ 3 / La)))) :=
  ⟨_, fun w P La D hw hK hP hLa hD => by
    subst hP hLa
    have hw0 : 0 ≤ w := by linarith
    have p1 := one_le_wpow hw 6000
    have bP := Bd.cw hw0 2 (by norm_num) 6000
    have e1 := Bd.add hw (Bd.cmul hw 2 (by norm_num) bP) (Bd.const (w := w) zero_le_one le_rfl)
    have e2 := Bd.mul hw (Bd.add hw (Bd.cmul hw 4 (by norm_num) bP)
      (Bd.const (w := w) zero_le_two le_rfl)) bP
    have hl1 := Bd_log (2 * (2 * w ^ 6000) ^ 2) 8 w 12000 (by nlinarith) (le_of_eq (by ring))
      (by norm_num) hw
    have hl2 := Bd_log ((2 * w ^ 6000) ^ 2) 4 w 12000 (by nlinarith) (le_of_eq (by ring))
      (by norm_num) hw
    have hq : Bd w 16 12600 (2 * (2 * w ^ 6000) ^ 3 / w ^ 5400) := by
      refine Bd.of_eq (Bd.cw hw0 16 (by norm_num) 12600) ?_
      have : (0 : ℝ) < w ^ 5400 := by positivity
      field_simp; ring
    have e3 := Bd.add hw (Bd.mul hw (Bd.cmul hw 6 (by norm_num) (Bd.pow hw bP 2)) hl1)
      (Bd.mul hw hl2 hq)
    have e4 := Bd.mul hw e1 (Bd.add hw e2 (Bd.mul hw (Bd.cmul hw 4 (by norm_num) hD) e3))
    exact Bd.mono hw (by norm_num) e4⟩

set_option maxHeartbeats 2000000 in
/-- The second (major-arc) part. -/
lemma T2_bd (K cJ cE : ℝ) : ∃ M : ℝ, ∀ (w F E N La A2 Y A1 L L0 J D D' R : ℝ), 1 ≤ w → 1 ≤ K →
    1 ≤ F → Bd w cE 4186 E → N = 32 * w ^ 18000 * F → La = w ^ 5400 → A2 = 2 * w ^ 6000 →
    Y = w ^ 6000 → A1 = w ^ 6000 + 1 → L = w ^ 1800 * F → L0 = w ^ 600 → R = w ^ 4800 →
    Bd w cJ 9624 J → Bd w (10 * K) 20 D → Bd w (3 * K) 24 D' →
    Bd w M 25104 ((8 * E ^ 4 * (N * La / A2 ^ 3 + La) + 64 * D ^ 4 *
      (2 * Y ^ 4 * (3 * (4 * N / (Y * A1 ^ 2)) ^ 3 + 2) / L ^ 2 +
        L0 ^ (-(1 : ℝ) / 3) * (Y ^ 4 * (6 * (4 * N / (Y * A1 ^ 2)) + 5)))) *
      (La * J + D' * R ^ 4) / N) :=
  ⟨_, fun w F E N La A2 Y A1 L L0 J D D' R hw hK hF hE hN hLa hA2 hY hA1 hL hL0 hR hJ hD hD' => by
    subst hN hLa hA2 hY hA1 hL hL0 hR
    have hw0 : 0 ≤ w := by linarith
    have hwp : 0 < w := by linarith
    have hF0 : 0 < F := by linarith
    have p1 := one_le_wpow hw 6000
    have hN0 : (0 : ℝ) < 32 * w ^ 18000 * F := by positivity
    -- x = 4N/(Y a₁²) ≤ 128 F
    set x := 4 * (32 * w ^ 18000 * F) / (w ^ 6000 * (w ^ 6000 + 1) ^ 2) with hxd
    have hx0 : 0 ≤ x := by positivity
    have hx : x ≤ 128 * F := by
      rw [hxd, div_le_iff₀ (by positivity)]
      have e : w ^ 18000 = (w ^ 6000) ^ 3 := by ring
      rw [e]
      have h0 : 0 ≤ w ^ 6000 := by positivity
      have : (w ^ 6000) ^ 3 ≤ w ^ 6000 * (w ^ 6000 + 1) ^ 2 := by nlinarith
      nlinarith
    set Gc := 2 * (w ^ 6000) ^ 4 * (3 * x ^ 3 + 2) / (w ^ 1800 * F) ^ 2 with hGc
    set Gf := (w ^ 6000) ^ 4 * (6 * x + 5) with hGf
    set p := (w ^ 600) ^ (-(1 : ℝ) / 3) with hp
    set Z := w ^ 5400 * J + D' * (w ^ 4800) ^ 4 with hZ
    have hGc0 : 0 ≤ Gc / (32 * w ^ 18000 * F) := by positivity
    have hGf0 : 0 ≤ Gf / (32 * w ^ 18000 * F) := by positivity
    have hp0 : 0 ≤ p := by positivity
    have bGc : Bd w ((3 * 128 ^ 3 + 2) / 16) 2400 (Gc / (32 * w ^ 18000 * F)) := by
      refine ⟨hGc0, ?_⟩
      rw [div_le_iff₀ hN0, hGc, div_le_iff₀ (by positivity)]
      have e : (3 * 128 ^ 3 + 2) / 16 * w ^ 2400 * (32 * w ^ 18000 * F) * (w ^ 1800 * F) ^ 2 =
          2 * (w ^ 6000) ^ 4 * ((3 * 128 ^ 3 + 2) * F ^ 3) := by ring
      rw [e]
      have hx3 : x ^ 3 ≤ (128 * F) ^ 3 := pow_le_pow_left₀ hx0 hx 3
      have hF3 : 1 ≤ F ^ 3 := one_le_pow₀ hF
      have : 3 * x ^ 3 + 2 ≤ (3 * 128 ^ 3 + 2) * F ^ 3 := by nlinarith
      have h0 : 0 ≤ 2 * (w ^ 6000) ^ 4 := by positivity
      exact mul_le_mul_of_nonneg_left this h0
    have bGf : Bd w (773 / 32) 6000 (Gf / (32 * w ^ 18000 * F)) := by
      refine ⟨hGf0, ?_⟩
      rw [div_le_iff₀ hN0, hGf]
      have e : 773 / 32 * w ^ 6000 * (32 * w ^ 18000 * F) = (w ^ 6000) ^ 4 * (773 * F) := by ring
      rw [e]
      have : 6 * x + 5 ≤ 773 * F := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hpw : p * w ^ 200 ≤ 1 := by
      rw [hp, ← Real.rpow_natCast_mul hw0, ← Real.rpow_natCast w 200, ← Real.rpow_add hwp]
      norm_num
    have hinv : (1 / (2 * w ^ 6000) ^ 3 + 1 / (32 * w ^ 18000 * F)) * w ^ 18000 ≤ 2 := by
      have h1 : 1 / (2 * w ^ 6000) ^ 3 * w ^ 18000 = 1 / 8 := by
        have : (0 : ℝ) < w ^ 6000 := by positivity
        field_simp; ring
      have h2 : 1 / (32 * w ^ 18000 * F) * w ^ 18000 ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hN0]
        have : (0 : ℝ) ≤ w ^ 18000 := by positivity
        nlinarith
      rw [add_mul]; linarith
    have bZ := Bd.add hw (Bd.mul hw (Bd.wpow hw0 5400) hJ)
      (Bd.mul hw hD' (Bd.pow hw (Bd.wpow hw0 4800) 4))
    have bE4 := Bd.pow hw hE 4
    have q1 := Bd.cmul hw 8 (by norm_num) (Bd.mul_inv hw (Bd.mono hw (show _ ≤ 23368 + 18000 by norm_num)
      (Bd.mul hw (Bd.mul hw bE4 (Bd.wpow hw0 5400)) bZ)) (by positivity) hinv)
    have bD4 := Bd.pow hw hD 4
    have q2 := Bd.cmul hw 64 (by norm_num) (Bd.mul hw (Bd.mul hw bD4 bGc) bZ)
    have q3 := Bd.cmul hw 64 (by norm_num) (Bd.mul_inv hw (Bd.mono hw (show _ ≤ 25104 + 200 by norm_num)
      (Bd.mul hw (Bd.mul hw bD4 bGf) bZ)) hp0 hpw)
    have q := Bd.mono hw (show _ ≤ 25104 by norm_num) (Bd.add hw (Bd.add hw q1 q2) q3)
    refine Bd.of_eq q ?_
    clear_value x Gc Gf p Z
    subst hZ
    field_simp
    ring⟩

end Weyl

#print axioms Weyl.T1_bd
#print axioms Weyl.B_bd
#print axioms Weyl.T2_bd
