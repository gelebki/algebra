import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_350 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (350 * (2 ^ k) ^ 3) ((350 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 350 80056 14432 k hk (by norm_num) ⟨10007, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80056 / 8 = 50035 by norm_num, show 21 * 80056 / 4 = 420294 by norm_num]
        exact num_generic 50035 420294 621457418377352883298250572673576563170976000 579950257164149828160871972000 134988786052000 (by norm_num) (fun x => by ring))

theorem slice_351 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (351 * (2 ^ k) ^ 3) ((351 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 351 80128 14458 k hk (by norm_num) ⟨10016, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80128 / 8 = 50080 by norm_num, show 21 * 80128 / 4 = 420672 by norm_num]
        exact num_generic 50080 420672 622462155813989279172260247598824730132480000 580943455258497862610194432000 135231705088000 (by norm_num) (fun x => by ring))

theorem slice_352 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (352 * (2 ^ k) ^ 3) ((352 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 352 80208 14487 k hk (by norm_num) ⟨10026, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80208 / 8 = 50130 by norm_num, show 21 * 80208 / 4 = 421092 by norm_num]
        exact num_generic 50130 421092 623579110699482100245377561982365252661120000 582047842979786595588079632000 135501871248000 (by norm_num) (fun x => by ring))

theorem slice_353 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (353 * (2 ^ k) ^ 3) ((353 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 353 80280 14511 k hk (by norm_num) ⟨10035, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80280 / 8 = 50175 by norm_num, show 21 * 80280 / 4 = 421470 by norm_num]
        exact num_generic 50175 421470 624584890850680738597592206251895124901600000 583042542248163581371772100000 135745251300000 (by norm_num) (fun x => by ring))

theorem slice_354 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (354 * (2 ^ k) ^ 3) ((354 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 354 80360 14543 k hk (by norm_num) ⟨10045, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80360 / 8 = 50225 by norm_num, show 21 * 80360 / 4 = 421890 by norm_num]
        exact num_generic 50225 421890 625703001578618767382672767290871627206400000 584148596728547079938188900000 136015929700000 (by norm_num) (fun x => by ring))

theorem slice_355 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (355 * (2 ^ k) ^ 3) ((355 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 355 80432 14567 k hk (by norm_num) ⟨10054, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80432 / 8 = 50270 by norm_num, show 21 * 80432 / 4 = 422268 by norm_num]
        exact num_generic 50270 422268 626709819529369843080201454177008579797632000 585144794988250196289475600000 136259770768000 (by norm_num) (fun x => by ring))

theorem slice_356 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (356 * (2 ^ k) ^ 3) ((356 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 356 80512 14591 k hk (by norm_num) ⟨10064, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80512 / 8 = 50320 by norm_num, show 21 * 80512 / 4 = 422688 by norm_num]
        exact num_generic 50320 422688 627829080633458789695190048639200417349632000 586252513800206148442792960000 136530961408000 (by norm_num) (fun x => by ring))

theorem slice_357 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (357 * (2 ^ k) ^ 3) ((357 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 357 80584 14620 k hk (by norm_num) ⟨10073, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80584 / 8 = 50365 by norm_num, show 21 * 80584 / 4 = 423066 by norm_num]
        exact num_generic 50365 423066 628836931459442386083224321051621915067712000 587250208864398054525513796000 136775263492000 (by norm_num) (fun x => by ring))

theorem slice_358 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (358 * (2 ^ k) ^ 3) ((358 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 358 80656 14650 k hk (by norm_num) ⟨10082, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80656 / 8 = 50410 by norm_num, show 21 * 80656 / 4 = 423444 by norm_num]
        exact num_generic 50410 423444 629845269820697949100151434426982523861376000 588248612176779775633558672000 137019783952000 (by norm_num) (fun x => by ring))

theorem slice_359 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (359 * (2 ^ k) ^ 3) ((359 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 359 80736 14674 k hk (by norm_num) ⟨10092, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80736 / 8 = 50460 by norm_num, show 21 * 80736 / 4 = 423864 by norm_num]
        exact num_generic 50460 423864 630966216230629481190193461343157473668096000 589358779253519071984506432000 137291729472000 (by norm_num) (fun x => by ring))

theorem slice_360 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (360 * (2 ^ k) ^ 3) ((360 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 360 80808 14706 k hk (by norm_num) ⟨10101, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80808 / 8 = 50505 by norm_num, show 21 * 80808 / 4 = 424242 by norm_num]
        exact num_generic 50505 424242 631975580193255379186324680603046633921920000 590358676140145872213204132000 137536710948000 (by norm_num) (fun x => by ring))

theorem slice_361 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (361 * (2 ^ k) ^ 3) ((361 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 361 80880 14733 k hk (by norm_num) ⟨10110, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80880 / 8 = 50550 by norm_num, show 21 * 80880 / 4 = 424620 by norm_num]
        exact num_generic 50550 424620 632985428240850821472036369565416084585600000 591359279742720410986803600000 137781910800000 (by norm_num) (fun x => by ring))

theorem slice_362 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (362 * (2 ^ k) ^ 3) ((362 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 362 80960 14764 k hk (by norm_num) ⟨10120, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 80960 / 8 = 50600 by norm_num, show 21 * 80960 / 4 = 425040 by norm_num]
        exact num_generic 50600 425040 634108048029653602555558199887074519654400000 592471889787603774812934400000 138054611200000 (by norm_num) (fun x => by ring))

theorem slice_363 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (363 * (2 ^ k) ^ 3) ((363 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 363 81032 14790 k hk (by norm_num) ⟨10129, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81032 / 8 = 50645 by norm_num, show 21 * 81032 / 4 = 425418 by norm_num]
        exact num_generic 50645 425418 635118914384538004543567684609346828189632000 593473983725200558178407300000 138300272068000 (by norm_num) (fun x => by ring))

theorem slice_364 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (364 * (2 ^ k) ^ 3) ((364 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 364 81104 14816 k hk (by norm_num) ⟨10138, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81104 / 8 = 50690 by norm_num, show 21 * 81104 / 4 = 425796 by norm_num]
        exact num_generic 50690 425796 636130261364512017634979821755439169663872000 594476782842249734384044816000 138546151312000 (by norm_num) (fun x => by ring))

theorem slice_365 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (365 * (2 ^ k) ^ 3) ((365 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 365 81184 14849 k hk (by norm_num) ⟨10148, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81184 / 8 = 50740 by norm_num, show 21 * 81184 / 4 = 426216 by norm_num]
        exact num_generic 50740 426216 637254542572107266327663074766224644416512000 595591830543935229915896896000 138819606592000 (by norm_num) (fun x => by ring))

theorem slice_366 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (366 * (2 ^ k) ^ 3) ((366 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 366 81256 14873 k hk (by norm_num) ⟨10157, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81256 / 8 = 50785 by norm_num, show 21 * 81256 / 4 = 426594 by norm_num]
        exact num_generic 50785 426594 638266900545069674278861867064724450251776000 596596116747804692266630372000 139065946852000 (by norm_num) (fun x => by ring))

theorem slice_367 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (367 * (2 ^ k) ^ 3) ((367 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 367 81328 14903 k hk (by norm_num) ⟨10166, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81328 / 8 = 50830 by norm_num, show 21 * 81328 / 4 = 426972 by norm_num]
        exact num_generic 50830 426972 639279735673664249300420048490182594750080000 597601106590377932528476432000 139312505488000 (by norm_num) (fun x => by ring))

theorem slice_368 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (368 * (2 ^ k) ^ 3) ((368 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 368 81400 14932 k hk (by norm_num) ⟨10175, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81400 / 8 = 50875 by norm_num, show 21 * 81400 / 4 = 427350 by norm_num]
        exact num_generic 50875 427350 640293046840674242090896293643568865940000000 598606799575511047272902500000 139559282500000 (by norm_num) (fun x => by ring))

theorem slice_369 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (369 * (2 ^ k) ^ 3) ((369 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 369 81480 14956 k hk (by norm_num) ⟨10185, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81480 / 8 = 50925 by norm_num, show 21 * 81480 / 4 = 427770 by norm_num]
        exact num_generic 50925 427770 641419505093928954788430457293382360449600000 599725060295033408991740100000 139833735300000 (by norm_num) (fun x => by ring))

theorem slice_370 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (370 * (2 ^ k) ^ 3) ((370 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 370 81552 14982 k hk (by norm_num) ⟨10194, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81552 / 8 = 50970 by norm_num, show 21 * 81552 / 4 = 428148 by norm_num]
        exact num_generic 50970 428148 642433817557589382452110002592778083458432000 600732236060947746791652240000 140080973328000 (by norm_num) (fun x => by ring))

theorem slice_371 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (371 * (2 ^ k) ^ 3) ((371 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 371 81624 15004 k hk (by norm_num) ⟨10203, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81624 / 8 = 51015 by norm_num, show 21 * 81624 / 4 = 428526 by norm_num]
        exact num_generic 51015 428526 643448602577551787375449294656331197390432000 601740113423052952670104836000 140328429732000 (by norm_num) (fun x => by ring))

theorem slice_372 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (372 * (2 ^ k) ^ 3) ((372 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 372 81696 15025 k hk (by norm_num) ⟨10212, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81696 / 8 = 51060 by norm_num, show 21 * 81696 / 4 = 428904 by norm_num]
        exact num_generic 51060 428904 644463859032531421389652169406362155508736000 602748691883398568795890752000 140576104512000 (by norm_num) (fun x => by ring))

theorem slice_373 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (373 * (2 ^ k) ^ 3) ((373 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 373 81768 15055 k hk (by norm_num) ⟨10221, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81768 / 8 = 51105 by norm_num, show 21 * 81768 / 4 = 429282 by norm_num]
        exact num_generic 51105 429282 645479585800254023087917231735249680998400000 603757970943594705185800932000 140823997668000 (by norm_num) (fun x => by ring))

theorem slice_374 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (374 * (2 ^ k) ^ 3) ((374 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 374 81840 15078 k hk (by norm_num) ⟨10230, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81840 / 8 = 51150 by norm_num, show 21 * 81840 / 4 = 429660 by norm_num]
        exact num_generic 51150 429660 646495781757455817825437855505430766966400000 604767950104812039704624400000 141072109200000 (by norm_num) (fun x => by ring))

theorem slice_375 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (375 * (2 ^ k) ^ 3) ((375 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 375 81920 15110 k hk (by norm_num) ⟨10240, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81920 / 8 = 51200 by norm_num, show 21 * 81920 / 4 = 430080 by norm_num]
        exact num_generic 51200 430080 647625437293088022469191416370194651545600000 605890969671702821837209600000 141348044800000 (by norm_num) (fun x => by ring))

theorem slice_376 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (376 * (2 ^ k) ^ 3) ((376 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 376 81992 15134 k hk (by norm_num) ⟨10249, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 81992 / 8 = 51245 by norm_num, show 21 * 81992 / 4 = 430458 by norm_num]
        exact num_generic 51245 430458 648642620068216756152662773774481062522432000 606902425183856502467649220000 141596617348000 (by norm_num) (fun x => by ring))

theorem slice_377 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (377 * (2 ^ k) ^ 3) ((377 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 377 82064 15164 k hk (by norm_num) ⟨10258, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82064 / 8 = 51290 by norm_num, show 21 * 82064 / 4 = 430836 by norm_num]
        exact num_generic 51290 430836 649660268531898274631217106691966047341952000 607914579242307738846629776000 141845408272000 (by norm_num) (fun x => by ring))

theorem slice_378 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (378 * (2 ^ k) ^ 3) ((378 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 378 82136 15193 k hk (by norm_num) ⟨10267, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82136 / 8 = 51335 by norm_num, show 21 * 82136 / 4 = 431214 by norm_num]
        exact num_generic 51335 431214 650678381556800804392692950306437264345696000 608927431346420654436265732000 142094417572000 (by norm_num) (fun x => by ring))

theorem slice_379 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (379 * (2 ^ k) ^ 3) ((379 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 379 82208 15225 k hk (by norm_num) ⟨10276, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82208 / 8 = 51380 by norm_num, show 21 * 82208 / 4 = 431592 by norm_num]
        exact num_generic 51380 431592 651696958014603058686923608771740641797120000 609940980995119940546669632000 142343645248000 (by norm_num) (fun x => by ring))

theorem slice_380 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (380 * (2 ^ k) ^ 3) ((380 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 380 82280 15251 k hk (by norm_num) ⟨10285, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82280 / 8 = 51425 by norm_num, show 21 * 82280 / 4 = 431970 by norm_num]
        exact num_generic 51425 431970 652715996775994237525737155211780377881600000 610955227686890856335952100000 142593091300000 (by norm_num) (fun x => by ring))

theorem slice_381 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (381 * (2 ^ k) ^ 3) ((381 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 381 82352 15278 k hk (by norm_num) ⟨10294, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82352 / 8 = 51470 by norm_num, show 21 * 82352 / 4 = 432348 by norm_num]
        exact num_generic 51470 432348 653735496710674027682956431720518940706432000 611970170919779228810221840000 142842755728000 (by norm_num) (fun x => by ring))

theorem slice_382 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (382 * (2 ^ k) ^ 3) ((382 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 382 82424 15304 k hk (by norm_num) ⟨10303, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82424 / 8 = 51515 by norm_num, show 21 * 82424 / 4 = 432726 by norm_num]
        exact num_generic 51515 432726 654755456687352602694399049361977068300832000 612985810191391452823585636000 143092638532000 (by norm_num) (fun x => by ring))

theorem slice_383 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (383 * (2 ^ k) ^ 3) ((383 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 383 82496 15329 k hk (by norm_num) ⟨10312, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82496 / 8 = 51560 by norm_num, show 21 * 82496 / 4 = 433104 by norm_num]
        exact num_generic 51560 433104 655775875573750622857877388170233768615936000 614002144998894491078148352000 143342739712000 (by norm_num) (fun x => by ring))

theorem slice_384 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (384 * (2 ^ k) ^ 3) ((384 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 384 82568 15358 k hk (by norm_num) ⟨10321, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82568 / 8 = 51605 by norm_num, show 21 * 82568 / 4 = 433482 by norm_num]
        exact num_generic 51605 433482 656796752236599235233198597149426319524800000 615019174839015874124012932000 143593059268000 (by norm_num) (fun x => by ring))

theorem slice_385 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (385 * (2 ^ k) ^ 3) ((385 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 385 82640 15391 k hk (by norm_num) ⟨10330, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82640 / 8 = 51650 by norm_num, show 21 * 82640 / 4 = 433860 by norm_num]
        exact num_generic 51650 433860 657818085541640073642164594273750268822400000 616036899208043700359280400000 143843597200000 (by norm_num) (fun x => by ring))

theorem slice_386 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (386 * (2 ^ k) ^ 3) ((386 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 386 82712 15418 k hk (by norm_num) ⟨10339, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82712 / 8 = 51695 by norm_num, show 21 * 82712 / 4 = 434238 by norm_num]
        exact num_generic 51695 434238 658839874353625258668572066487459434225632000 617055317601826636030049860000 144094353508000 (by norm_num) (fun x => by ring))

theorem slice_387 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (387 * (2 ^ k) ^ 3) ((387 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 387 82784 15450 k hk (by norm_num) ⟨10348, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82784 / 8 = 51740 by norm_num, show 21 * 82784 / 4 = 434616 by norm_num]
        exact num_generic 51740 434616 659862117536317397658212469704865903373312000 618074429515773915230418496000 144345328192000 (by norm_num) (fun x => by ring))

theorem slice_388 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (388 * (2 ^ k) ^ 3) ((388 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 388 82848 15472 k hk (by norm_num) ⟨10356, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82848 / 8 = 51780 by norm_num, show 21 * 82848 / 4 = 434952 by norm_num]
        exact num_generic 51780 434952 660771158670840905728400051327188374819840000 618980888578811609021332032000 144568600128000 (by norm_num) (fun x => by ring))

theorem slice_389 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (389 * (2 ^ k) ^ 3) ((389 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 389 82920 15505 k hk (by norm_num) ⟨10365, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82920 / 8 = 51825 by norm_num, show 21 * 82920 / 4 = 435330 by norm_num]
        exact num_generic 51825 435330 661794257005708636834401859848835587705600000 620001309097014395887232100000 144819987300000 (by norm_num) (fun x => by ring))

theorem slice_390 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (390 * (2 ^ k) ^ 3) ((390 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 390 82992 15530 k hk (by norm_num) ⟨10374, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 82992 / 8 = 51870 by norm_num, show 21 * 82992 / 4 = 435708 by norm_num]
        exact num_generic 51870 435708 662817806423261366294041791538692960162432000 621022421675206454046408720000 145071592848000 (by norm_num) (fun x => by ring))

theorem slice_391 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (391 * (2 ^ k) ^ 3) ((391 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 391 83064 15553 k hk (by norm_num) ⟨10383, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83064 / 8 = 51915 by norm_num, show 21 * 83064 / 4 = 436086 by norm_num]
        exact num_generic 51915 436086 663841805783413594416424292750188073969952000 622044225807088114779618276000 145323416772000 (by norm_num) (fun x => by ring))

theorem slice_392 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (392 * (2 ^ k) ^ 3) ((392 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 392 83136 15581 k hk (by norm_num) ⟨10392, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83136 / 8 = 51960 by norm_num, show 21 * 83136 / 4 = 436464 by norm_num]
        exact num_generic 51960 436464 664866253945090308272648578806806780829696000 623066720985920277215615232000 145575459072000 (by norm_num) (fun x => by ring))

theorem slice_393 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (393 * (2 ^ k) ^ 3) ((393 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 393 83208 15610 k hk (by norm_num) ⟨10401, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83208 / 8 = 52005 by norm_num, show 21 * 83208 / 4 = 436842 by norm_num]
        exact num_generic 52005 436842 665891149766226981695808634002093202365120000 624089906704524408331152132000 145827719748000 (by norm_num) (fun x => by ring))

theorem slice_394 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (394 * (2 ^ k) ^ 3) ((394 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 394 83280 15635 k hk (by norm_num) ⟨10410, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83280 / 8 = 52050 by norm_num, show 21 * 83280 / 4 = 437220 by norm_num]
        exact num_generic 52050 437220 666916492103769575280993211599649730121600000 625113782455282542950979600000 146080198800000 (by norm_num) (fun x => by ring))

theorem slice_395 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (395 * (2 ^ k) ^ 3) ((395 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 395 83344 15654 k hk (by norm_num) ⟨10418, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83344 / 8 = 52090 by norm_num, show 21 * 83344 / 4 = 437556 by norm_num]
        exact num_generic 52090 437556 667828281443359729084823618332322744132992000 626024473109276446316999056000 146304807952000 (by norm_num) (fun x => by ring))

theorem slice_396 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (396 * (2 ^ k) ^ 3) ((396 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 396 83416 15680 k hk (by norm_num) ⟨10427, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83416 / 8 = 52135 by norm_num, show 21 * 83416 / 4 = 437934 by norm_num]
        exact num_generic 52135 437934 668854464078577456718589554298006385285216000 627049650867566717461644292000 146557699492000 (by norm_num) (fun x => by ring))

theorem slice_397 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (397 * (2 ^ k) ^ 3) ((397 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 397 83488 15707 k hk (by norm_num) ⟨10436, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83488 / 8 = 52180 by norm_num, show 21 * 83488 / 4 = 438312 by norm_num]
        exact num_generic 52180 438312 669881089922486613847199619395089421992960000 628075517189090677540589632000 146810809408000 (by norm_num) (fun x => by ring))

theorem slice_398 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (398 * (2 ^ k) ^ 3) ((398 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 398 83560 15728 k hk (by norm_num) ⟨10445, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83560 / 8 = 52225 by norm_num, show 21 * 83560 / 4 = 438690 by norm_num]
        exact num_generic 52225 438690 670908157828185054029055557326289739942400000 629102071564521458565244900000 147064137700000 (by norm_num) (fun x => by ring))

theorem slice_399 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (399 * (2 ^ k) ^ 3) ((399 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 399 83624 15752 k hk (by norm_num) ⟨10453, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 83624 / 8 = 52265 by norm_num, show 21 * 83624 / 4 = 439026 by norm_num]
        exact num_generic 52265 439026 671821477263346934769945356367070268866432000 630015141556092159946556836000 147289501732000 (by norm_num) (fun x => by ring))

end Tetrahedral
