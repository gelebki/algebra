import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_300 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (300 * (2 ^ k) ^ 3) ((300 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 300 76040 12950 k hk (by norm_num) ⟨9505, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76040 / 8 = 47525 by norm_num, show 21 * 76040 / 4 = 399210 by norm_num]
        exact num_generic 47525 399210 566231624064845090258403814938382857630400000 525693005826375226423600900000 121785093700000 (by norm_num) (fun x => by ring))

theorem slice_301 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (301 * (2 ^ k) ^ 3) ((301 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 301 76128 12987 k hk (by norm_num) ⟨9516, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76128 / 8 = 47580 by norm_num, show 21 * 76128 / 4 = 399672 by norm_num]
        exact num_generic 47580 399672 567423903012560701394650830034503848340480000 526857589290736672402554432000 122067137088000 (by norm_num) (fun x => by ring))

theorem slice_302 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (302 * (2 ^ k) ^ 3) ((302 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 302 76216 13020 k hk (by norm_num) ⟨9527, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76216 / 8 = 47635 by norm_num, show 21 * 76216 / 4 = 400134 by norm_num]
        exact num_generic 47635 400134 568617009811366789090193035593404111840416000 528023274967962782776281892000 122349506692000 (by norm_num) (fun x => by ring))

theorem slice_303 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (303 * (2 ^ k) ^ 3) ((303 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 303 76296 13055 k hk (by norm_num) ⟨9537, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76296 / 8 = 47685 by norm_num, show 21 * 76296 / 4 = 400554 by norm_num]
        exact num_generic 47685 400554 569702369130624561973802520765627918035136000 529083944971471697240104452000 122606489412000 (by norm_num) (fun x => by ring))

theorem slice_304 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (304 * (2 ^ k) ^ 3) ((304 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 304 76384 13081 k hk (by norm_num) ⟨9548, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76384 / 8 = 47740 by norm_num, show 21 * 76384 / 4 = 401016 by norm_num]
        exact num_generic 47740 401016 570897051063070155997166504618950636506112000 530251732515431951876332096000 122889481792000 (by norm_num) (fun x => by ring))

theorem slice_305 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (305 * (2 ^ k) ^ 3) ((305 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 305 76464 13111 k hk (by norm_num) ⟨9558, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76464 / 8 = 47790 by norm_num, show 21 * 76464 / 4 = 401436 by norm_num]
        exact num_generic 47790 401436 571983839150387946543511123081339658305152000 531314311898402214630844176000 123147030672000 (by norm_num) (fun x => by ring))

theorem slice_306 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (306 * (2 ^ k) ^ 3) ((306 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 306 76544 13147 k hk (by norm_num) ⟨9568, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76544 / 8 = 47840 by norm_num, show 21 * 76544 / 4 = 401856 by norm_num]
        exact num_generic 47840 401856 573071305371126430576751608556716692078592000 532377799518337215618912256000 123404849152000 (by norm_num) (fun x => by ring))

theorem slice_307 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (307 * (2 ^ k) ^ 3) ((307 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 307 76632 13179 k hk (by norm_num) ⟨9579, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76632 / 8 = 47895 by norm_num, show 21 * 76632 / 4 = 402318 by norm_num]
        exact num_generic 47895 402318 574268299736646582909654389495968178401632000 533548684149507896146906500000 123688760868000 (by norm_num) (fun x => by ring))

theorem slice_308 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (308 * (2 ^ k) ^ 3) ((308 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 308 76712 13207 k hk (by norm_num) ⟨9589, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76712 / 8 = 47945 by norm_num, show 21 * 76712 / 4 = 402738 by norm_num]
        exact num_generic 47945 402738 575357185341182841838511327700687365045632000 534614076981454641009437860000 123947145508000 (by norm_num) (fun x => by ring))

theorem slice_309 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (309 * (2 ^ k) ^ 3) ((309 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 309 76800 13240 k hk (by norm_num) ⟨9600, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76800 / 8 = 48000 by norm_num, show 21 * 76800 / 4 = 403200 by norm_num]
        exact num_generic 48000 403200 576555737524865071909584644093100687360000000 535787055789742776360960000000 124231680000000 (by norm_num) (fun x => by ring))

theorem slice_310 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (310 * (2 ^ k) ^ 3) ((310 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 310 76880 13271 k hk (by norm_num) ⟨9610, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76880 / 8 = 48050 by norm_num, show 21 * 76880 / 4 = 403620 by norm_num]
        exact num_generic 48050 403620 577646036138825503683542267795389508425600000 536854351002910728874243600000 124490630800000 (by norm_num) (fun x => by ring))

theorem slice_311 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (311 * (2 ^ k) ^ 3) ((311 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 311 76960 13304 k hk (by norm_num) ⟨9620, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 76960 / 8 = 48100 by norm_num, show 21 * 76960 / 4 = 404040 by norm_num]
        exact num_generic 48100 404040 578737005369938436050363561321274709734400000 537922551115149816817614400000 124749851200000 (by norm_num) (fun x => by ring))

theorem slice_312 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (312 * (2 ^ k) ^ 3) ((312 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 312 77048 13332 k hk (by norm_num) ⟨9631, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77048 / 8 = 48155 by norm_num, show 21 * 77048 / 4 = 404502 by norm_num]
        exact num_generic 48155 404502 579937844356220686662325882383791335697440000 539098615628431192501074532000 125035305028000 (by norm_num) (fun x => by ring))

theorem slice_313 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (313 * (2 ^ k) ^ 3) ((313 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 313 77128 13368 k hk (by norm_num) ⟨9641, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77128 / 8 = 48205 by norm_num, show 21 * 77128 / 4 = 404922 by norm_num]
        exact num_generic 48205 404922 581030217161440828587462848236169417788480000 540168713931769033184276932000 125295091588000 (by norm_num) (fun x => by ring))

theorem slice_314 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (314 * (2 ^ k) ^ 3) ((314 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 314 77208 13397 k hk (by norm_num) ⟨9651, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77208 / 8 = 48255 by norm_num, show 21 * 77208 / 4 = 405342 by norm_num]
        exact num_generic 48255 405342 582123256083558615254111388304498061457120000 541239715135663386238632132000 125555147748000 (by norm_num) (fun x => by ring))

theorem slice_315 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (315 * (2 ^ k) ^ 3) ((315 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 315 77288 13427 k hk (by norm_num) ⟨9661, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77288 / 8 = 48305 by norm_num, show 21 * 77288 / 4 = 405762 by norm_num]
        exact num_generic 48305 405762 583216959667787174307253161991869775087360000 542311618594059099019756132000 125815473508000 (by norm_num) (fun x => by ring))

theorem slice_316 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (316 * (2 ^ k) ^ 3) ((316 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 316 77376 13459 k hk (by norm_num) ⟨9672, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77376 / 8 = 48360 by norm_num, show 21 * 77376 / 4 = 406224 by norm_num]
        exact num_generic 48360 406224 584420799557043392889922492028831589113856000 543491753730357281480646912000 126102143232000 (by norm_num) (fun x => by ring))

theorem slice_317 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (317 * (2 ^ k) ^ 3) ((317 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 317 77456 13495 k hk (by norm_num) ⟨9682, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77456 / 8 = 48410 by norm_num, show 21 * 77456 / 4 = 406644 by norm_num]
        exact num_generic 48410 406644 585515894189664190524672025503322680712576000 544565549817316882733456272000 126363035152000 (by norm_num) (fun x => by ring))

theorem slice_318 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (318 * (2 ^ k) ^ 3) ((318 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 318 77536 13523 k hk (by norm_num) ⟨9692, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77536 / 8 = 48460 by norm_num, show 21 * 77536 / 4 = 407064 by norm_num]
        exact num_generic 48460 407064 586611648964972007796153176503676212919296000 545640246151750520376788032000 126624196672000 (by norm_num) (fun x => by ring))

theorem slice_319 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (319 * (2 ^ k) ^ 3) ((319 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 319 77616 13549 k hk (by norm_num) ⟨9702, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77616 / 8 = 48510 by norm_num, show 21 * 77616 / 4 = 407484 by norm_num]
        exact num_generic 48510 407484 587708062421996457220828404276360561638016000 546715842084857009418738192000 126885627792000 (by norm_num) (fun x => by ring))

theorem slice_320 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (320 * (2 ^ k) ^ 3) ((320 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 320 77696 13573 k hk (by norm_num) ⟨9712, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77696 / 8 = 48560 by norm_num, show 21 * 77696 / 4 = 407904 by norm_num]
        exact num_generic 48560 407904 588805133098258976893570119249155289972736000 547792336967165400880202752000 127147328512000 (by norm_num) (fun x => by ring))

theorem slice_321 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (321 * (2 ^ k) ^ 3) ((321 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 321 77776 13601 k hk (by norm_num) ⟨9722, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77776 / 8 = 48610 by norm_num, show 21 * 77776 / 4 = 408324 by norm_num]
        exact num_generic 48610 408324 589902859529772830487660683031151148227456000 548869730148534981794877712000 127409298832000 (by norm_num) (fun x => by ring))

theorem slice_322 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (322 * (2 ^ k) ^ 3) ((322 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 322 77856 13620 k hk (by norm_num) ⟨9732, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77856 / 8 = 48660 by norm_num, show 21 * 77856 / 4 = 408744 by norm_num]
        exact num_generic 48660 408744 591001240251043107254792408412750073906176000 549948020978155275209259072000 127671538752000 (by norm_num) (fun x => by ring))

theorem slice_323 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (323 * (2 ^ k) ^ 3) ((323 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 323 77936 13653 k hk (by norm_num) ⟨9742, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 77936 / 8 = 48710 by norm_num, show 21 * 77936 / 4 = 409164 by norm_num]
        exact num_generic 48710 409164 592100273795066722025067559365665191712896000 551027208804546040182642832000 127934048272000 (by norm_num) (fun x => by ring))

theorem slice_324 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (324 * (2 ^ k) ^ 3) ((324 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 324 78016 13681 k hk (by norm_num) ⟨9752, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78016 / 8 = 48760 by norm_num, show 21 * 78016 / 4 = 409584 by norm_num]
        exact num_generic 48760 409584 593199958693332415206998351042920813551616000 552107292975557271787124992000 128196827392000 (by norm_num) (fun x => by ring))

theorem slice_325 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (325 * (2 ^ k) ^ 3) ((325 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 325 78104 13707 k hk (by norm_num) ⟨9763, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78104 / 8 = 48815 by norm_num, show 21 * 78104 / 4 = 410046 by norm_num]
        exact num_generic 48815 410046 594410362641061083623671899362917070459872000 553296420062545887227829316000 128486195812000 (by norm_num) (fun x => by ring))

theorem slice_326 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (326 * (2 ^ k) ^ 3) ((326 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 326 78184 13740 k hk (by norm_num) ⟨9773, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78184 / 8 = 48865 by norm_num, show 21 * 78184 / 4 = 410466 by norm_num]
        exact num_generic 48865 410466 595511410596521877585343464714444702272512000 554378384431532387620231396000 128749541092000 (by norm_num) (fun x => by ring))

theorem slice_327 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (327 * (2 ^ k) ^ 3) ((327 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 327 78264 13764 k hk (by norm_num) ⟨9783, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78264 / 8 = 48915 by norm_num, show 21 * 78264 / 4 = 410886 by norm_num]
        exact num_generic 48915 410886 596613105344255396775853777521920799675552000 555461243119217989228573476000 129013155972000 (by norm_num) (fun x => by ring))

theorem slice_328 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (328 * (2 ^ k) ^ 3) ((328 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 328 78336 13790 k hk (by norm_num) ⟨9792, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78336 / 8 = 48960 by norm_num, show 21 * 78336 / 4 = 411264 by norm_num]
        exact num_generic 48960 411264 597605182405804675465870519401726131306496000 556436580039365026405957632000 129250639872000 (by norm_num) (fun x => by ring))

theorem slice_329 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (329 * (2 ^ k) ^ 3) ((329 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 329 78416 13821 k hk (by norm_num) ⟨9802, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78416 / 8 = 49010 by norm_num, show 21 * 78416 / 4 = 411684 by norm_num]
        exact num_generic 49010 411684 598708101994825762078111033341940503865216000 557521136127786777695371792000 129514766992000 (by norm_num) (fun x => by ring))

theorem slice_330 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (330 * (2 ^ k) ^ 3) ((330 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 330 78496 13853 k hk (by norm_num) ⟨9812, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78496 / 8 = 49060 by norm_num, show 21 * 78496 / 4 = 412104 by norm_num]
        exact num_generic 49060 412104 599811664095349706699689453732176183079936000 558606584633863922317260352000 129779163712000 (by norm_num) (fun x => by ring))

theorem slice_331 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (331 * (2 ^ k) ^ 3) ((331 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 331 78576 13885 k hk (by norm_num) ⟨9822, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78576 / 8 = 49110 by norm_num, show 21 * 78576 / 4 = 412524 by norm_num]
        exact num_generic 49110 412524 600915867228308028787987653994635791254656000 559692924900758107433319312000 130043830032000 (by norm_num) (fun x => by ring))

theorem slice_332 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (332 * (2 ^ k) ^ 3) ((332 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 332 78656 13910 k hk (by norm_num) ⟨9832, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78656 / 8 = 49160 by norm_num, show 21 * 78656 / 4 = 412944 by norm_num]
        exact num_generic 49160 412944 602020709913124073378797458732833137893376000 560780156270961216218044672000 130308765952000 (by norm_num) (fun x => by ring))

theorem slice_333 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (333 * (2 ^ k) ^ 3) ((333 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 333 78736 13936 k hk (by norm_num) ⟨9842, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78736 / 8 = 49210 by norm_num, show 21 * 78736 / 4 = 413364 by norm_num]
        exact num_generic 49210 413364 603126190667713011086320643731593219700096000 561868278086295367858732432000 130573971472000 (by norm_num) (fun x => by ring))

theorem slice_334 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (334 * (2 ^ k) ^ 3) ((334 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 334 78816 13969 k hk (by norm_num) ⟨9852, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78816 / 8 = 49260 by norm_num, show 21 * 78816 / 4 = 413784 by norm_num]
        exact num_generic 49260 413784 604232308008481838103168935957052220578816000 562957289687912917555478592000 130839446592000 (by norm_num) (fun x => by ring))

theorem slice_335 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (335 * (2 ^ k) ^ 3) ((335 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 335 78896 13996 k hk (by norm_num) ⟨9862, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78896 / 8 = 49310 by norm_num, show 21 * 78896 / 4 = 414204 by norm_num]
        exact num_generic 49310 414204 605339060450329376200364013556657511633536000 564047190416296456521179152000 131105191312000 (by norm_num) (fun x => by ring))

theorem slice_336 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (336 * (2 ^ k) ^ 3) ((336 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 336 78968 14028 k hk (by norm_num) ⟨9871, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 78968 / 8 = 49355 by norm_num, show 21 * 78968 / 4 = 414582 by norm_num]
        exact num_generic 49355 414582 606335679430762991149827430915132457716000000 565028860729595703115688932000 131344592068000 (by norm_num) (fun x => by ring))

theorem slice_337 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (337 * (2 ^ k) ^ 3) ((337 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 337 79048 14064 k hk (by norm_num) ⟨9881, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79048 / 8 = 49405 by norm_num, show 21 * 79048 / 4 = 415002 by norm_num]
        exact num_generic 49405 415002 607443634467804807587921364177699224453440000 566120448979465400763774532000 131610849028000 (by norm_num) (fun x => by ring))

theorem slice_338 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (338 * (2 ^ k) ^ 3) ((338 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 338 79128 14095 k hk (by norm_num) ⟨9891, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79128 / 8 = 49455 by norm_num, show 21 * 79128 / 4 = 415422 by norm_num]
        exact num_generic 49455 415422 608552220290603191888233223372324421184480000 567212924439713086850596932000 131877375588000 (by norm_num) (fun x => by ring))

theorem slice_339 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (339 * (2 ^ k) ^ 3) ((339 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 339 79208 14123 k hk (by norm_num) ⟨9901, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79208 / 8 = 49505 by norm_num, show 21 * 79208 / 4 = 415842 by norm_num]
        exact num_generic 49505 415842 609661435408175085577583496253569049093120000 568306286448209273038972132000 132144171748000 (by norm_num) (fun x => by ring))

theorem slice_340 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (340 * (2 ^ k) ^ 3) ((340 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 340 79280 14145 k hk (by norm_num) ⟨9910, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79280 / 8 = 49550 by norm_num, show 21 * 79280 / 4 = 416220 by norm_num]
        exact num_generic 49550 416220 610660265827508299092085647712963349161600000 569291069706818565147619600000 132384518800000 (by norm_num) (fun x => by ring))

theorem slice_341 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (341 * (2 ^ k) ^ 3) ((341 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 341 79360 14182 k hk (by norm_num) ⟨9920, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79360 / 8 = 49600 by norm_num, show 21 * 79360 / 4 = 416640 by norm_num]
        exact num_generic 49600 416640 611770672492090007836074590518466471526400000 570386114330421401439846400000 132651827200000 (by norm_num) (fun x => by ring))

theorem slice_342 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (342 * (2 ^ k) ^ 3) ((342 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 342 79440 14208 k hk (by norm_num) ⟨9930, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79440 / 8 = 49650 by norm_num, show 21 * 79440 / 4 = 417060 by norm_num]
        exact num_generic 49650 417060 612881704119065630042789635429130692118400000 571482043578309706308176400000 132919405200000 (by norm_num) (fun x => by ring))

theorem slice_343 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (343 * (2 ^ k) ^ 3) ((343 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 343 79520 14237 k hk (by norm_num) ⟨9940, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79520 / 8 = 49700 by norm_num, show 21 * 79520 / 4 = 417480 by norm_num]
        exact num_generic 49700 417480 613993359211570226994850079806630642201600000 572578856785741911865345600000 133187252800000 (by norm_num) (fun x => by ring))

theorem slice_344 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (344 * (2 ^ k) ^ 3) ((344 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 344 79592 14259 k hk (by norm_num) ⟨9949, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79592 / 8 = 49745 by norm_num, show 21 * 79592 / 4 = 417858 by norm_num]
        exact num_generic 49745 417858 614994380619477422303601574595019082546432000 573566743907892305159896420000 133428546148000 (by norm_num) (fun x => by ring))

theorem slice_345 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (345 * (2 ^ k) ^ 3) ((345 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 345 79672 14287 k hk (by norm_num) ⟨9959, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79672 / 8 = 49795 by norm_num, show 21 * 79672 / 4 = 418278 by norm_num]
        exact num_generic 49795 418278 616107216167222638414509682346786544752032000 574665234804696142776290980000 133696905988000 (by norm_num) (fun x => by ring))

theorem slice_346 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (346 * (2 ^ k) ^ 3) ((346 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 346 79744 14315 k hk (by norm_num) ⟨9968, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79744 / 8 = 49840 by norm_num, show 21 * 79744 / 4 = 418656 by norm_num]
        exact num_generic 49840 418656 617109297547268393762479289829986241544192000 575654630764778918198035456000 133938660352000 (by norm_num) (fun x => by ring))

theorem slice_347 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (347 * (2 ^ k) ^ 3) ((347 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 347 79824 14347 k hk (by norm_num) ⟨9978, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79824 / 8 = 49890 by norm_num, show 21 * 79824 / 4 = 419076 by norm_num]
        exact num_generic 49890 419076 618223308130782722242864503348813453532032000 576754796944225568618635536000 134207532432000 (by norm_num) (fun x => by ring))

theorem slice_348 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (348 * (2 ^ k) ^ 3) ((348 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 348 79904 14376 k hk (by norm_num) ⟨9988, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79904 / 8 = 49940 by norm_num, show 21 * 79904 / 4 = 419496 by norm_num]
        exact num_generic 49940 419496 619337934973880531676634264114366350902272000 577855843883133479167383616000 134476674112000 (by norm_num) (fun x => by ring))

theorem slice_349 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (349 * (2 ^ k) ^ 3) ((349 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 349 79976 14404 k hk (by norm_num) ⟨9997, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 79976 / 8 = 49985 by norm_num, show 21 * 79976 / 4 = 419874 by norm_num]
        exact num_generic 49985 419874 620341624790254991461465573330306097952256000 578847538624884261584944612000 134719132132000 (by norm_num) (fun x => by ring))

end Tetrahedral
