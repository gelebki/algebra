import Proofs.Uniform.Cert.W50_0
import Proofs.Uniform.Cert.W50_1
import Proofs.Uniform.Cert.W50_2
import Proofs.Uniform.Cert.W50_3
import Proofs.Uniform.Cert.W50_4
import Proofs.Uniform.Cert.W50_5
import Proofs.Uniform.Cert.W50_6

namespace Tetrahedral
open Simplex

/-- Checked whole-band bound: 9911078400/23488102400 of every band, for g = 2^(l+2) ≥ 2^16. -/
theorem band_W50 (l : ℕ) (hl : 14 ≤ l) :
    9911078400 * (2 ^ l) ^ 3 ≤ 2 ^ 20 *
      ((Finset.Ico (3200 * (2 ^ l) ^ 3) (25600 * (2 ^ l) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  have h := (cntS_acc l 0 50 1400 0 _ (by norm_num) (by norm_num) (W50_c0 l hl)
    (cntS_acc l 50 100 1400 0 _ (by norm_num) (by norm_num) (W50_c50 l hl)
    (cntS_acc l 100 150 1400 336844800 _ (by norm_num) (by norm_num) (W50_c100 l hl)
    (cntS_acc l 150 200 1400 461747200 _ (by norm_num) (by norm_num) (W50_c150 l hl)
    (cntS_acc l 200 250 1400 582246400 _ (by norm_num) (by norm_num) (W50_c200 l hl)
    (cntS_acc l 250 300 1400 665907200 _ (by norm_num) (by norm_num) (W50_c250 l hl)
    (cntS_acc l 300 350 1400 520192000 _ (by norm_num) (by norm_num) (W50_c300 l hl)
    (cntS_acc l 350 400 1400 390963200 _ (by norm_num) (by norm_num) (W50_c350 l hl)
    (cntS_acc l 400 450 1400 283929600 _ (by norm_num) (by norm_num) (W50_c400 l hl)
    (cntS_acc l 450 500 1400 260556800 _ (by norm_num) (by norm_num) (W50_c450 l hl)
    (cntS_acc l 500 550 1400 242457600 _ (by norm_num) (by norm_num) (W50_c500 l hl)
    (cntS_acc l 550 600 1400 231270400 _ (by norm_num) (by norm_num) (W50_c550 l hl)
    (cntS_acc l 600 650 1400 221081600 _ (by norm_num) (by norm_num) (W50_c600 l hl)
    (cntS_acc l 650 700 1400 203212800 _ (by norm_num) (by norm_num) (W50_c650 l hl)
    (cntS_acc l 700 750 1400 390720000 _ (by norm_num) (by norm_num) (W50_c700 l hl)
    (cntS_acc l 750 800 1400 491251200 _ (by norm_num) (by norm_num) (W50_c750 l hl)
    (cntS_acc l 800 850 1400 558604800 _ (by norm_num) (by norm_num) (W50_c800 l hl)
    (cntS_acc l 850 900 1400 612864000 _ (by norm_num) (by norm_num) (W50_c850 l hl)
    (cntS_acc l 900 950 1400 404070400 _ (by norm_num) (by norm_num) (W50_c900 l hl)
    (cntS_acc l 950 1000 1400 359116800 _ (by norm_num) (by norm_num) (W50_c950 l hl)
    (cntS_acc l 1000 1050 1400 318310400 _ (by norm_num) (by norm_num) (W50_c1000 l hl)
    (cntS_acc l 1050 1100 1400 291328000 _ (by norm_num) (by norm_num) (W50_c1050 l hl)
    (cntS_acc l 1100 1150 1400 269875200 _ (by norm_num) (by norm_num) (W50_c1100 l hl)
    (cntS_acc l 1150 1200 1400 251187200 _ (by norm_num) (by norm_num) (W50_c1150 l hl)
    (cntS_acc l 1200 1250 1400 334387200 _ (by norm_num) (by norm_num) (W50_c1200 l hl)
    (cntS_acc l 1250 1300 1400 259916800 _ (by norm_num) (by norm_num) (W50_c1250 l hl)
    (cntS_acc l 1300 1350 1400 444608000 _ (by norm_num) (by norm_num) (W50_c1300 l hl)
    (W50_c1350 l hl))))))))))))))))))))))))))))
  rw [← cntS_band]
  have e : (9911078400 : ℕ) = (0 + (0 + (336844800 + (461747200 + (582246400 + (665907200 + (520192000 + (390963200 + (283929600 + (260556800 + (242457600 + (231270400 + (221081600 + (203212800 + (390720000 + (491251200 + (558604800 + (612864000 + (404070400 + (359116800 + (318310400 + (291328000 + (269875200 + (251187200 + (334387200 + (259916800 + (444608000 + 524428800))))))))))))))))))))))))))) := by norm_num
  rw [e]; exact h

end Tetrahedral

#print axioms Tetrahedral.band_W50
