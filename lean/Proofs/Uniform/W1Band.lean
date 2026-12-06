import Proofs.Uniform.Cert.W1_0
import Proofs.Uniform.Cert.W1_1
import Proofs.Uniform.Cert.W1_2
import Proofs.Uniform.Cert.W1_3
import Proofs.Uniform.Cert.W1_4
import Proofs.Uniform.Cert.W1_5
import Proofs.Uniform.Cert.W1_6
import Proofs.Uniform.Cert.W1_7
import Proofs.Uniform.Cert.W1_8
import Proofs.Uniform.Cert.W1_9
import Proofs.Uniform.Cert.W1_10
import Proofs.Uniform.Cert.W1_11
import Proofs.Uniform.Cert.W1_12
import Proofs.Uniform.Cert.W1_13
import Proofs.Uniform.Cert.W1_14
import Proofs.Uniform.Cert.W1_15
import Proofs.Uniform.Cert.W1_16
import Proofs.Uniform.Cert.W1_17
import Proofs.Uniform.Cert.W1_18
import Proofs.Uniform.Cert.W1_19
import Proofs.Uniform.Cert.W1_20
import Proofs.Uniform.Cert.W1_21
import Proofs.Uniform.Cert.W1_22
import Proofs.Uniform.Cert.W1_23
import Proofs.Uniform.Cert.W1_24
import Proofs.Uniform.Cert.W1_25
import Proofs.Uniform.Cert.W1_26
import Proofs.Uniform.Cert.W1_27

namespace Tetrahedral
open Simplex

/-- All strips. -/
theorem band_W1_cnt (l : ℕ) (hl : 14 ≤ l) : 14347368704 * (2 ^ l) ^ 3 ≤ 2 ^ 20 * cntS l 0 1400 := by
  have h := (cntS_acc l 0 50 1400 470462464 _ (by norm_num) (by norm_num) (W1_f0 l hl)
    (cntS_acc l 50 100 1400 434643968 _ (by norm_num) (by norm_num) (W1_f1 l hl)
    (cntS_acc l 100 150 1400 509084160 _ (by norm_num) (by norm_num) (W1_f2 l hl)
    (cntS_acc l 150 200 1400 599218688 _ (by norm_num) (by norm_num) (W1_f3 l hl)
    (cntS_acc l 200 250 1400 673166336 _ (by norm_num) (by norm_num) (W1_f4 l hl)
    (cntS_acc l 250 300 1400 725086208 _ (by norm_num) (by norm_num) (W1_f5 l hl)
    (cntS_acc l 300 350 1400 648433152 _ (by norm_num) (by norm_num) (W1_f6 l hl)
    (cntS_acc l 350 400 1400 600439808 _ (by norm_num) (by norm_num) (W1_f7 l hl)
    (cntS_acc l 400 450 1400 420803072 _ (by norm_num) (by norm_num) (W1_f8 l hl)
    (cntS_acc l 450 500 1400 374352384 _ (by norm_num) (by norm_num) (W1_f9 l hl)
    (cntS_acc l 500 550 1400 346927104 _ (by norm_num) (by norm_num) (W1_f10 l hl)
    (cntS_acc l 550 600 1400 331222528 _ (by norm_num) (by norm_num) (W1_f11 l hl)
    (cntS_acc l 600 650 1400 314946048 _ (by norm_num) (by norm_num) (W1_f12 l hl)
    (cntS_acc l 650 700 1400 471143424 _ (by norm_num) (by norm_num) (W1_f13 l hl)
    (cntS_acc l 700 750 1400 511608064 _ (by norm_num) (by norm_num) (W1_f14 l hl)
    (cntS_acc l 750 800 1400 564313088 _ (by norm_num) (by norm_num) (W1_f15 l hl)
    (cntS_acc l 800 850 1400 622362368 _ (by norm_num) (by norm_num) (W1_f16 l hl)
    (cntS_acc l 850 900 1400 668263168 _ (by norm_num) (by norm_num) (W1_f17 l hl)
    (cntS_acc l 900 950 1400 553994752 _ (by norm_num) (by norm_num) (W1_f18 l hl)
    (cntS_acc l 950 1000 1400 483274240 _ (by norm_num) (by norm_num) (W1_f19 l hl)
    (cntS_acc l 1000 1050 1400 434145280 _ (by norm_num) (by norm_num) (W1_f20 l hl)
    (cntS_acc l 1050 1100 1400 396471296 _ (by norm_num) (by norm_num) (W1_f21 l hl)
    (cntS_acc l 1100 1150 1400 364715008 _ (by norm_num) (by norm_num) (W1_f22 l hl)
    (cntS_acc l 1150 1200 1400 606261760 _ (by norm_num) (by norm_num) (W1_f23 l hl)
    (cntS_acc l 1200 1250 1400 509938176 _ (by norm_num) (by norm_num) (W1_f24 l hl)
    (cntS_acc l 1250 1300 1400 540278016 _ (by norm_num) (by norm_num) (W1_f25 l hl)
    (cntS_acc l 1300 1350 1400 555651840 _ (by norm_num) (by norm_num) (W1_f26 l hl)
    (W1_f27 l hl))))))))))))))))))))))))))))
  have e : (14347368704 : ℕ) = (470462464 + (434643968 + (509084160 + (599218688 + (673166336 + (725086208 + (648433152 + (600439808 + (420803072 + (374352384 + (346927104 + (331222528 + (314946048 + (471143424 + (511608064 + (564313088 + (622362368 + (668263168 + (553994752 + (483274240 + (434145280 + (396471296 + (364715008 + (606261760 + (509938176 + (540278016 + (555651840 + 616162304))))))))))))))))))))))))))) := by norm_num
  rw [e]; exact h

/-- Checked whole-band bound: 14347368704/23488102400 of every band [3200·D³, 25600·D³), D = 2^l, l ≥ 14. -/
theorem band_W1 (l : ℕ) (hl : 14 ≤ l) :
    14347368704 * (2 ^ l) ^ 3 ≤ 2 ^ 20 *
      ((Finset.Ico (3200 * (2 ^ l) ^ 3) (25600 * (2 ^ l) ^ 3)).filter (fun n => SumOfAtMost 3 7 n)).card := by
  rw [← cntS_band]; exact band_W1_cnt l hl

end Tetrahedral

#print axioms Tetrahedral.band_W1
