import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_100 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (100 * (2 ^ k) ^ 3) ((100 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 100 52728 4190 k hk (by norm_num) ⟨6591, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 52728 / 8 = 32955 by norm_num, show 21 * 52728 / 4 = 276822 by norm_num]
        exact num_generic 32955 276822 285069610096371775783685718122861001077280000 258459138186804557487832932000 58558846788000 (by norm_num) (fun x => by ring))

theorem slice_101 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (101 * (2 ^ k) ^ 3) ((101 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 101 52896 4255 k hk (by norm_num) ⟨6612, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 52896 / 8 = 33060 by norm_num, show 21 * 52896 / 4 = 277704 by norm_num]
        exact num_generic 33060 277704 286812887746722385200380357683270035649536000 260074920341405997167257152000 58932597312000 (by norm_num) (fun x => by ring))

theorem slice_102 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (102 * (2 ^ k) ^ 3) ((102 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 102 53072 4324 k hk (by norm_num) ⟨6634, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 53072 / 8 = 33170 by norm_num, show 21 * 53072 / 4 = 278628 by norm_num]
        exact num_generic 33170 278628 288644085158338497358953080509371375452032000 261772694957898086410251280000 59325420688000 (by norm_num) (fun x => by ring))

theorem slice_103 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (103 * (2 ^ k) ^ 3) ((103 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 103 53248 4391 k hk (by norm_num) ⟨6656, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 53248 / 8 = 33280 by norm_num, show 21 * 53248 / 4 = 279552 by norm_num]
        exact num_generic 33280 279552 290480292740184557357287044887413302231040000 263475632829440892083372032000 59719548928000 (by norm_num) (fun x => by ring))

theorem slice_104 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (104 * (2 ^ k) ^ 3) ((104 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 104 53416 4450 k hk (by norm_num) ⟨6677, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 53416 / 8 = 33385 by norm_num, show 21 * 53416 / 4 = 280434 by norm_num]
        exact num_generic 33385 280434 292237700281054095784588571338899534265216000 265105976629344505098384292000 60096979492000 (by norm_num) (fun x => by ring))

theorem slice_105 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (105 * (2 ^ k) ^ 3) ((105 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 105 53592 4516 k hk (by norm_num) ⟨6699, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 53592 / 8 = 33495 by norm_num, show 21 * 53592 / 4 = 281358 by norm_num]
        exact num_generic 33495 281358 294083669623752692713615183898089564206432000 266818992619824679046124420000 60493658148000 (by norm_num) (fun x => by ring))

theorem slice_106 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (106 * (2 ^ k) ^ 3) ((106 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 106 53760 4585 k hk (by norm_num) ⟨6720, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 53760 / 8 = 33600 by norm_num, show 21 * 53760 / 4 = 282240 by norm_num]
        exact num_generic 33600 282240 295850375657990929387660402164436461158400000 268458947759926012284518400000 60873523200000 (by norm_num) (fun x => by ring))

theorem slice_107 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (107 * (2 ^ k) ^ 3) ((107 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 107 53928 4653 k hk (by norm_num) ⟨6741, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 53928 / 8 = 33705 by norm_num, show 21 * 53928 / 4 = 283122 by norm_num]
        exact num_generic 33705 283122 297621608552410964384957868639697759274880000 270103590475651865735104932000 61254577188000 (by norm_num) (fun x => by ring))

theorem slice_108 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (108 * (2 ^ k) ^ 3) ((108 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 108 54096 4709 k hk (by norm_num) ⟨6762, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 54096 / 8 = 33810 by norm_num, show 21 * 54096 / 4 = 284004 by norm_num]
        exact num_generic 33810 284004 299397358906369700289296378190580325310336000 271752916592278074183873552000 61636820112000 (by norm_num) (fun x => by ring))

theorem slice_109 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (109 * (2 ^ k) ^ 3) ((109 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 109 54264 4771 k hk (by norm_num) ⟨6783, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 54264 / 8 = 33915 by norm_num, show 21 * 54264 / 4 = 284886 by norm_num]
        exact num_generic 33915 284886 301177617289892912715939297253049125803552000 273406921922054835417349476000 62020251972000 (by norm_num) (fun x => by ring))

theorem slice_110 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (110 * (2 ^ k) ^ 3) ((110 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 110 54424 4833 k hk (by norm_num) ⟨6803, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 54424 / 8 = 34015 by norm_num, show 21 * 54424 / 4 = 285726 by norm_num]
        exact num_generic 34015 285726 302877283948821349374650791642812439236832000 274986511538791761657757636000 62386530532000 (by norm_num) (fun x => by ring))

theorem slice_111 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (111 * (2 ^ k) ^ 3) ((111 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 111 54592 4898 k hk (by norm_num) ⟨6824, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 54592 / 8 = 34120 by norm_num, show 21 * 54592 / 4 = 286608 by norm_num]
        exact num_generic 34120 286608 304666316434029450170069170674317686546432000 276649640356281224834033920000 62772283648000 (by norm_num) (fun x => by ring))

theorem slice_112 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (112 * (2 ^ k) ^ 3) ((112 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 112 54752 4958 k hk (by norm_num) ⟨6844, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 54752 / 8 = 34220 by norm_num, show 21 * 54752 / 4 = 287448 by norm_num]
        exact num_generic 34220 287448 306374322132577702899904502346138051730432000 278237911349417933811480640000 63140772928000 (by norm_num) (fun x => by ring))

theorem slice_113 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (113 * (2 ^ k) ^ 3) ((113 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 113 54920 5018 k hk (by norm_num) ⟨6865, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 54920 / 8 = 34325 by norm_num, show 21 * 54920 / 4 = 288330 by norm_num]
        exact num_generic 34325 288330 308172092444287794977472155907441754225600000 279910147545202788996852100000 63528847300000 (by norm_num) (fun x => by ring))

theorem slice_114 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (114 * (2 ^ k) ^ 3) ((114 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 114 55080 5076 k hk (by norm_num) ⟨6885, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 55080 / 8 = 34425 by norm_num, show 21 * 55080 / 4 = 289170 by norm_num]
        exact num_generic 34425 289170 309888402530717739147427203143478940713600000 281507084526276277012664100000 63899547300000 (by norm_num) (fun x => by ring))

theorem slice_115 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (115 * (2 ^ k) ^ 3) ((115 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 115 55240 5135 k hk (by norm_num) ⟨6905, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 55240 / 8 = 34525 by norm_num, show 21 * 55240 / 4 = 290010 by norm_num]
        exact num_generic 34525 290010 311608750901110161525761381427166309614400000 283108243206602890327384900000 64271325700000 (by norm_num) (fun x => by ring))

theorem slice_116 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (116 * (2 ^ k) ^ 3) ((116 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 116 55400 5193 k hk (by norm_num) ⟨6925, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 55400 / 8 = 34625 by norm_num, show 21 * 55400 / 4 = 290850 by norm_num]
        exact num_generic 34625 290850 313333129236360350307707406153583138240000000 284713619891757990815702500000 64644182500000 (by norm_num) (fun x => by ring))

theorem slice_117 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (117 * (2 ^ k) ^ 3) ((117 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 117 55560 5257 k hk (by norm_num) ⟨6945, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 55560 / 8 = 34725 by norm_num, show 21 * 55560 / 4 = 291690 by norm_num]
        exact num_generic 34725 291690 315061529193232802943057211618787699102400000 286323210876600716557104900000 65018117700000 (by norm_num) (fun x => by ring))

theorem slice_118 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (118 * (2 ^ k) ^ 3) ((118 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 118 55712 5313 k hk (by norm_num) ⟨6964, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 55712 / 8 = 34820 by norm_num, show 21 * 55712 / 4 = 292488 by norm_num]
        exact num_generic 34820 292488 316707226558462175651584510709245076165632000 287856222422959892900983360000 65374355008000 (by norm_num) (fun x => by ring))

theorem slice_119 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (119 * (2 ^ k) ^ 3) ((119 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 119 55872 5375 k hk (by norm_num) ⟨6984, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 55872 / 8 = 34920 by norm_num, show 21 * 55872 / 4 = 293328 by norm_num]
        exact num_generic 34920 293328 318443444588882115863629911563312087212032000 289474020594699074510618880000 65750393088000 (by norm_num) (fun x => by ring))

theorem slice_120 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (120 * (2 ^ k) ^ 3) ((120 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 120 56032 5441 k hk (by norm_num) ⟨7004, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56032 / 8 = 35020 by norm_num, show 21 * 56032 / 4 = 294168 by norm_num]
        exact num_generic 35020 294168 320183659487787567825340948451367605189632000 291096022073524939821044800000 66127509568000 (by norm_num) (fun x => by ring))

theorem slice_121 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (121 * (2 ^ k) ^ 3) ((121 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 121 56184 5495 k hk (by norm_num) ⟨7023, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56184 / 8 = 35115 by norm_num, show 21 * 56184 / 4 = 294966 by norm_num]
        exact num_generic 35115 294966 321840558055518427012620205628194505716512000 292640813378478088415559396000 66486769092000 (by norm_num) (fun x => by ring))

theorem slice_122 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (122 * (2 ^ k) ^ 3) ((122 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 122 56336 5563 k hk (by norm_num) ⟨7042, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56336 / 8 = 35210 by norm_num, show 21 * 56336 / 4 = 295764 by norm_num]
        exact num_generic 35210 295764 323501048926265576085576600905494061658496000 294189391564118751231743632000 66847001872000 (by norm_num) (fun x => by ring))

theorem slice_123 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (123 * (2 ^ k) ^ 3) ((123 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 123 56488 5626 k hk (by norm_num) ⟨7061, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56488 / 8 = 35305 by norm_num, show 21 * 56488 / 4 = 296562 by norm_num]
        exact num_generic 35305 296562 325165124825198797842413291993557072216960000 295741753399773325319092132000 67208207908000 (by norm_num) (fun x => by ring))

theorem slice_124 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (124 * (2 ^ k) ^ 3) ((124 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 124 56648 5686 k hk (by norm_num) ⟨7081, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56648 / 8 = 35405 by norm_num, show 21 * 56648 / 4 = 297402 by norm_num]
        exact num_generic 35405 297402 326920648669314643380061660758941593906240000 297379902528519763173294532000 67589476228000 (by norm_num) (fun x => by ring))

theorem slice_125 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (125 * (2 ^ k) ^ 3) ((125 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 125 56800 5746 k hk (by norm_num) ⟨7100, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56800 / 8 = 35500 by norm_num, show 21 * 56800 / 4 = 298200 by norm_num]
        exact num_generic 35500 298200 328592060435349407292011816358462079360000000 298940020645151618497960000000 67952680000000 (by norm_num) (fun x => by ring))

theorem slice_126 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (126 * (2 ^ k) ^ 3) ((126 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 126 56944 5798 k hk (by norm_num) ⟨7118, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 56944 / 8 = 35590 by norm_num, show 21 * 56944 / 4 = 298956 by norm_num]
        exact num_generic 35590 298956 330178789647992529004181589074717664241792000 300421508369158016839232656000 68297665552000 (by norm_num) (fun x => by ring))

theorem slice_127 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (127 * (2 ^ k) ^ 3) ((127 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 127 57096 5857 k hk (by norm_num) ⟨7137, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57096 / 8 = 35685 by norm_num, show 21 * 57096 / 4 = 299754 by norm_num]
        exact num_generic 35685 299754 331857132518274271886497536308052939462336000 301988972323563581354402052000 68662764612000 (by norm_num) (fun x => by ring))

theorem slice_128 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (128 * (2 ^ k) ^ 3) ((128 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 128 57248 5915 k hk (by norm_num) ⟨7156, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57248 / 8 = 35780 by norm_num, show 21 * 57248 / 4 = 300552 by norm_num]
        exact num_generic 35780 300552 333539023747770803249654439753088505943040000 303560203643688573524372032000 69028836928000 (by norm_num) (fun x => by ring))

theorem slice_129 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (129 * (2 ^ k) ^ 3) ((129 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 129 57392 5973 k hk (by norm_num) ⟨7174, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57392 / 8 = 35870 by norm_num, show 21 * 57392 / 4 = 301308 by norm_num]
        exact num_generic 35870 301308 335135660826972203238397824086121669538432000 305052210763442214516885520000 69376540048000 (by norm_num) (fun x => by ring))

theorem slice_130 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (130 * (2 ^ k) ^ 3) ((130 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 130 57544 6030 k hk (by norm_num) ⟨7193, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57544 / 8 = 35965 by norm_num, show 21 * 57544 / 4 = 302106 by norm_num]
        exact num_generic 35965 302106 336824440785555209555060297785940537526592000 306630769102989370378930756000 69744507652000 (by norm_num) (fun x => by ring))

theorem slice_131 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (131 * (2 ^ k) ^ 3) ((131 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 131 57688 6074 k hk (by norm_num) ⟨7211, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57688 / 8 = 36055 by norm_num, show 21 * 57688 / 4 = 302862 by norm_num]
        exact num_generic 36055 302862 338427590697939619121193671026229573342560000 308129711689315404518368132000 70094006308000 (by norm_num) (fun x => by ring))

theorem slice_132 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (132 * (2 ^ k) ^ 3) ((132 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 132 57840 6129 k hk (by norm_num) ⟨7230, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57840 / 8 = 36150 by norm_num, show 21 * 57840 / 4 = 303660 by norm_num]
        exact num_generic 36150 303660 340123231205319765259749264107418252086400000 309715584533722299887744400000 70463869200000 (by norm_num) (fun x => by ring))

theorem slice_133 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (133 * (2 ^ k) ^ 3) ((133 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 133 57984 6187 k hk (by norm_num) ⟨7248, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 57984 / 8 = 36240 by norm_num, show 21 * 57984 / 4 = 304416 by norm_num]
        exact num_generic 36240 304416 341732867185016769094203320053673546022912000 311221450700186483490333696000 70815163392000 (by norm_num) (fun x => by ring))

theorem slice_134 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (134 * (2 ^ k) ^ 3) ((134 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 134 58128 6247 k hk (by norm_num) ⟨7266, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58128 / 8 = 36330 by norm_num, show 21 * 58128 / 4 = 305172 by norm_num]
        exact num_generic 36330 305172 343345648829658054335331224015647062276480000 312730680778654679382924432000 71167331088000 (by norm_num) (fun x => by ring))

theorem slice_135 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (135 * (2 ^ k) ^ 3) ((135 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 135 58272 6301 k hk (by norm_num) ⟨7284, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58272 / 8 = 36420 by norm_num, show 21 * 58272 / 4 = 305928 by norm_num]
        exact num_generic 36420 305928 344961569756212915270441062992879337772032000 314243271934491825016879680000 71520372288000 (by norm_num) (fun x => by ring))

theorem slice_136 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (136 * (2 ^ k) ^ 3) ((136 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 136 58416 6352 k hk (by norm_num) ⟨7302, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58416 / 8 = 36510 by norm_num, show 21 * 58416 / 4 = 306684 by norm_num]
        exact num_generic 36510 306684 346580623565818434378757227505843228185216000 315759221326031943411531792000 71874286992000 (by norm_num) (fun x => by ring))

theorem slice_137 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (137 * (2 ^ k) ^ 3) ((137 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 137 58560 6406 k hk (by norm_num) ⟨7320, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58560 / 8 = 36600 by norm_num, show 21 * 58560 / 4 = 307440 by norm_num]
        exact num_generic 36600 307440 348202803843779482331420411595943907942400000 317278526104578143154182400000 72229075200000 (by norm_num) (fun x => by ring))

theorem slice_138 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (138 * (2 ^ k) ^ 3) ((138 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 138 58704 6463 k hk (by norm_num) ⟨7338, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58704 / 8 = 36690 by norm_num, show 21 * 58704 / 4 = 308196 by norm_num]
        exact num_generic 36690 308196 349828104159568717991487612825518870220672000 318801183414402618400102416000 72584736912000 (by norm_num) (fun x => by ring))

theorem slice_139 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (139 * (2 ^ k) ^ 3) ((139 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 139 58840 6508 k hk (by norm_num) ⟨7355, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58840 / 8 = 36775 by norm_num, show 21 * 58840 / 4 = 308910 by norm_num]
        exact num_generic 36775 308910 351365969053619018571376872593921060706400000 320242324398942897572176900000 72921441700000 (by norm_num) (fun x => by ring))

theorem slice_140 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (140 * (2 ^ k) ^ 3) ((140 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 140 58984 6560 k hk (by norm_num) ⟨7373, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 58984 / 8 = 36865 by norm_num, show 21 * 58984 / 4 = 309666 by norm_num]
        exact num_generic 36865 309666 352997317641662617335597181025529856870912000 321771492318161319105972196000 73278801892000 (by norm_num) (fun x => by ring))

theorem slice_141 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (141 * (2 ^ k) ^ 3) ((141 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 141 59120 6615 k hk (by norm_num) ⟨7390, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59120 / 8 = 36950 by norm_num, show 21 * 59120 / 4 = 310380 by norm_num]
        exact num_generic 36950 310380 354540883242367737482731550518154474857600000 323218777082132652873331600000 73617110800000 (by norm_num) (fun x => by ring))

theorem slice_142 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (142 * (2 ^ k) ^ 3) ((142 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 142 59264 6669 k hk (by norm_num) ⟨7408, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59264 / 8 = 37040 by norm_num, show 21 * 59264 / 4 = 311136 by norm_num]
        exact num_generic 37040 311136 356178255613462300223974102356542049943552000 324754444735354033319166976000 73976169472000 (by norm_num) (fun x => by ring))

theorem slice_143 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (143 * (2 ^ k) ^ 3) ((143 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 143 59400 6732 k hk (by norm_num) ⟨7425, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59400 / 8 = 37125 by norm_num, show 21 * 59400 / 4 = 311850 by norm_num]
        exact num_generic 37125 311850 357727498737166609185907646352891122040000000 326207862983145111185002500000 74316082500000 (by norm_num) (fun x => by ring))

theorem slice_144 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (144 * (2 ^ k) ^ 3) ((144 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 144 59536 6779 k hk (by norm_num) ⟨7442, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59536 / 8 = 37210 by norm_num, show 21 * 59536 / 4 = 312564 by norm_num]
        exact num_generic 37210 312564 359279491116993609782230383142153175207296000 327664256622229424604422032000 74656774672000 (by norm_num) (fun x => by ring))

theorem slice_145 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (145 * (2 ^ k) ^ 3) ((145 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 145 59680 6827 k hk (by norm_num) ⟨7460, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59680 / 8 = 37300 by norm_num, show 21 * 59680 / 4 = 313320 by norm_num]
        exact num_generic 37300 313320 360925767638836179661471660227888003097600000 329209560830471516305345600000 75018356800000 (by norm_num) (fun x => by ring))

theorem slice_146 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (146 * (2 ^ k) ^ 3) ((146 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 146 59816 6878 k hk (by norm_num) ⟨7477, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59816 / 8 = 37385 by norm_num, show 21 * 59816 / 4 = 314034 by norm_num]
        exact num_generic 37385 314034 362483402894390316155862244449054609682816000 330672072566895904383293092000 75360653092000 (by norm_num) (fun x => by ring))

theorem slice_147 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (147 * (2 ^ k) ^ 3) ((147 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 147 59952 6940 k hk (by norm_num) ⟨7494, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 59952 / 8 = 37470 by norm_num, show 21 * 59952 / 4 = 314748 by norm_num]
        exact num_generic 37470 314748 364043770518463549613754574545386000802432000 332137552195010991396353040000 75703728528000 (by norm_num) (fun x => by ring))

theorem slice_148 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (148 * (2 ^ k) ^ 3) ((148 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 148 60088 6986 k hk (by norm_num) ⟨7511, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60088 / 8 = 37555 by norm_num, show 21 * 60088 / 4 = 315462 by norm_num]
        exact num_generic 37555 315462 365606864964545220788339665439704230873760000 333605997251671241254660132000 76047583108000 (by norm_num) (fun x => by ring))

theorem slice_149 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (149 * (2 ^ k) ^ 3) ((149 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 149 60224 7042 k hk (by norm_num) ⟨7528, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60224 / 8 = 37640 by norm_num, show 21 * 60224 / 4 = 316176 by norm_num]
        exact num_generic 37640 316176 367172680673528246846246285316260520927232000 335077405268137182070855936000 76392216832000 (by norm_num) (fun x => by ring))

end Tetrahedral
