import Proofs.Uniform.Cert.IV5a
import Proofs.Uniform.Cert.IV5b
import Proofs.Uniform.Cert.IV12a
import Proofs.Uniform.Cert.IV12b

/-!
# The frozen interval: checked lower bound on `n ≡ 1 (mod 4)`, `127.5g³ ≤ n < 128g³`

`g = 4D`, `D = 2^l`, `l ≥ 16`: `[8160D³, 8192D³)` = strips 310, 311.  Base rules (residues mod 4096) and rule
445_five (residues mod 5) give `⌊16D²/20480⌋·⌊(D/16)/20480⌋·3189190656 ≤ #{n ≡ 1 (mod 4) seven-representable}`;
asymptotically `3189190656/(8·20480²) ≈ 95.0453%` of the `8D³` integers `n ≡ 1 (mod 4)` there.
-/

namespace Tetrahedral

open Simplex Finset

theorem frozen_interval_bound (l : ℕ) (hl : 16 ≤ l) :
    (16 * (2 ^ l) ^ 2 / 20480) * ((2 ^ l / 16) / 20480) * 3189190656 ≤
      ((Ico (8160 * (2 ^ l) ^ 3) (8192 * (2 ^ l) ^ 3)).filter (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  have h1 := iv5_c310 l hl
  have h2 := iv5_c311 l hl
  norm_num at h1 h2
  have hab : 8160 * (2 ^ l) ^ 3 ≤ 8176 * (2 ^ l) ^ 3 := by gcongr; norm_num
  have hbc : 8176 * (2 ^ l) ^ 3 ≤ 8192 * (2 ^ l) ^ 3 := by gcongr; norm_num
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  have e : (3189190656 : ℕ) = 1594628096 + 1594562560 := by norm_num
  rw [e, mul_add]
  exact Nat.add_le_add h1 h2

/-- **Frozen interval with the `1 mod 12` rule** (`rep445_of_mod12`): `l ≥ 16`,
`⌊16D²/12288⌋·⌊(D/16)/12288⌋·1157031936 ≤ #{n ∈ [8160D³, 8192D³) : n ≡ 1 (mod 4), seven}`;
limit `1157031936/(8·12288²) = 1157031936/1207959552 ≈ 95.784%`. -/
theorem frozen_interval_bound12 (l : ℕ) (hl : 16 ≤ l) :
    (16 * (2 ^ l) ^ 2 / 12288) * ((2 ^ l / 16) / 12288) * 1157031936 ≤
      ((Ico (8160 * (2 ^ l) ^ 3) (8192 * (2 ^ l) ^ 3)).filter (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  have h1 := iv12_c310 l hl
  have h2 := iv12_c311 l hl
  norm_num at h1 h2
  have hab : 8160 * (2 ^ l) ^ 3 ≤ 8176 * (2 ^ l) ^ 3 := by gcongr; norm_num
  have hbc : 8176 * (2 ^ l) ^ 3 ≤ 8192 * (2 ^ l) ^ 3 := by gcongr; norm_num
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  have e : (1157031936 : ℕ) = 578515968 + 578515968 := by norm_num
  rw [e, mul_add]
  exact Nat.add_le_add h1 h2

end Tetrahedral

#print axioms Tetrahedral.frozen_interval_bound
#print axioms Tetrahedral.frozen_interval_bound12
