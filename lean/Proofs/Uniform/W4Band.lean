import Proofs.Uniform.Cert.W4_0
import Proofs.Uniform.Cert.W4_1
import Proofs.Uniform.Cert.W4_2
import Proofs.Uniform.Cert.W4_3
import Proofs.Uniform.Cert.W4_4
import Proofs.Uniform.Cert.W4_5
import Proofs.Uniform.Cert.W4_6
import Proofs.Uniform.Cert.W4_7
import Proofs.Uniform.Cert.W4_8
import Proofs.Uniform.Cert.W4_9
import Proofs.Uniform.Cert.W4_10
import Proofs.Uniform.Cert.W4_11
import Proofs.Uniform.Cert.W4_12
import Proofs.Uniform.Cert.W4_13
import Proofs.Uniform.Cert.W4_14
import Proofs.Uniform.Cert.W4_15
import Proofs.Uniform.Cert.W4_16
import Proofs.Uniform.Cert.W4_17
import Proofs.Uniform.Cert.W4_18
import Proofs.Uniform.Cert.W4_19
import Proofs.Uniform.Cert.W4_20
import Proofs.Uniform.Cert.W4_21
import Proofs.Uniform.Cert.W4_22
import Proofs.Uniform.Cert.W4_23
import Proofs.Uniform.Cert.W4_24
import Proofs.Uniform.Cert.W4_25
import Proofs.Uniform.Cert.W4_26
import Proofs.Uniform.Cert.W4_27

namespace Tetrahedral
open Simplex

/-- All strips. -/
theorem band_W4_cnt (l : ℕ) (hl : 16 ≤ l) : 239450238976 * (2 ^ l) ^ 3 ≤ 2 ^ 24 * cntS l 0 1400 := by
  have h := (cntS_acc4 l 0 50 1400 7757511680 _ (by norm_num) (by norm_num) (W4_f0 l hl)
    (cntS_acc4 l 50 100 1400 7227002880 _ (by norm_num) (by norm_num) (W4_f1 l hl)
    (cntS_acc4 l 100 150 1400 8373708800 _ (by norm_num) (by norm_num) (W4_f2 l hl)
    (cntS_acc4 l 150 200 1400 9915429376 _ (by norm_num) (by norm_num) (W4_f3 l hl)
    (cntS_acc4 l 200 250 1400 11189178880 _ (by norm_num) (by norm_num) (W4_f4 l hl)
    (cntS_acc4 l 250 300 1400 12062016512 _ (by norm_num) (by norm_num) (W4_f5 l hl)
    (cntS_acc4 l 300 350 1400 10911033344 _ (by norm_num) (by norm_num) (W4_f6 l hl)
    (cntS_acc4 l 350 400 1400 10288984064 _ (by norm_num) (by norm_num) (W4_f7 l hl)
    (cntS_acc4 l 400 450 1400 7117409280 _ (by norm_num) (by norm_num) (W4_f8 l hl)
    (cntS_acc4 l 450 500 1400 6337182720 _ (by norm_num) (by norm_num) (W4_f9 l hl)
    (cntS_acc4 l 500 550 1400 5884704768 _ (by norm_num) (by norm_num) (W4_f10 l hl)
    (cntS_acc4 l 550 600 1400 5643510784 _ (by norm_num) (by norm_num) (W4_f11 l hl)
    (cntS_acc4 l 600 650 1400 5375935488 _ (by norm_num) (by norm_num) (W4_f12 l hl)
    (cntS_acc4 l 650 700 1400 7750241280 _ (by norm_num) (by norm_num) (W4_f13 l hl)
    (cntS_acc4 l 700 750 1400 8423098880 _ (by norm_num) (by norm_num) (W4_f14 l hl)
    (cntS_acc4 l 750 800 1400 9337622528 _ (by norm_num) (by norm_num) (W4_f15 l hl)
    (cntS_acc4 l 800 850 1400 10328056832 _ (by norm_num) (by norm_num) (W4_f16 l hl)
    (cntS_acc4 l 850 900 1400 11105418240 _ (by norm_num) (by norm_num) (W4_f17 l hl)
    (cntS_acc4 l 900 950 1400 9219817472 _ (by norm_num) (by norm_num) (W4_f18 l hl)
    (cntS_acc4 l 950 1000 1400 8154914816 _ (by norm_num) (by norm_num) (W4_f19 l hl)
    (cntS_acc4 l 1000 1050 1400 7373668352 _ (by norm_num) (by norm_num) (W4_f20 l hl)
    (cntS_acc4 l 1050 1100 1400 6735257600 _ (by norm_num) (by norm_num) (W4_f21 l hl)
    (cntS_acc4 l 1100 1150 1400 6192570368 _ (by norm_num) (by norm_num) (W4_f22 l hl)
    (cntS_acc4 l 1150 1200 1400 9988761600 _ (by norm_num) (by norm_num) (W4_f23 l hl)
    (cntS_acc4 l 1200 1250 1400 8567521280 _ (by norm_num) (by norm_num) (W4_f24 l hl)
    (cntS_acc4 l 1250 1300 1400 8975083008 _ (by norm_num) (by norm_num) (W4_f25 l hl)
    (cntS_acc4 l 1300 1350 1400 9117813760 _ (by norm_num) (by norm_num) (W4_f26 l hl)
    (W4_f27 l hl))))))))))))))))))))))))))))
  have e : (239450238976 : ℕ) = (7757511680 + (7227002880 + (8373708800 + (9915429376 + (11189178880 + (12062016512 + (10911033344 + (10288984064 + (7117409280 + (6337182720 + (5884704768 + (5643510784 + (5375935488 + (7750241280 + (8423098880 + (9337622528 + (10328056832 + (11105418240 + (9219817472 + (8154914816 + (7373668352 + (6735257600 + (6192570368 + (9988761600 + (8567521280 + (8975083008 + (9117813760 + 10096784384))))))))))))))))))))))))))) := by norm_num
  rw [e]; exact h

/-- Checked whole-band bound (residues mod 4096): 239450238976/375809638400 of every band [3200·D³, 25600·D³), D = 2^l, l ≥ 16. -/
theorem band_W4 (l : ℕ) (hl : 16 ≤ l) :
    239450238976 * (2 ^ l) ^ 3 ≤ 2 ^ 24 *
      ((Finset.Ico (3200 * (2 ^ l) ^ 3) (25600 * (2 ^ l) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  rw [← cntS_band]; exact band_W4_cnt l hl

end Tetrahedral

#print axioms Tetrahedral.band_W4
