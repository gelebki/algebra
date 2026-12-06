import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_150 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (150 * (2 ^ k) ^ 3) ((150 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 150 60352 7083 k hk (by norm_num) ⟨7544, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60352 / 8 = 37720 by norm_num, show 21 * 60352 / 4 = 316848 by norm_num]
        exact num_generic 37720 316848 368648870445878832570459563725696384786432000 336464964304376021495107840000 76717289728000 (by norm_num) (fun x => by ring))

theorem slice_151 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (151 * (2 ^ k) ^ 3) ((151 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 151 60488 7134 k hk (by norm_num) ⟨7561, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60488 / 8 = 37805 by norm_num, show 21 * 60488 / 4 = 317562 by norm_num]
        exact num_generic 37805 317562 370219952689713126733759324153760948368960000 337942116880281716916712132000 77063435908000 (by norm_num) (fun x => by ring))

theorem slice_152 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (152 * (2 ^ k) ^ 3) ((152 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 152 60624 7176 k hk (by norm_num) ⟨7578, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60624 / 8 = 37890 by norm_num, show 21 * 60624 / 4 = 318276 by norm_num]
        exact num_generic 37890 318276 371793739773126872957344937680006104642432000 339422225122573056358296336000 77410361232000 (by norm_num) (fun x => by ring))

theorem slice_153 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (153 * (2 ^ k) ^ 3) ((153 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 153 60752 7221 k hk (by norm_num) ⟨7594, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60752 / 8 = 37970 by norm_num, show 21 * 60752 / 4 = 318948 by norm_num]
        exact num_generic 37970 318948 373277416979730747841813362975603658690432000 340817965929411399602202640000 77737590928000 (by norm_num) (fun x => by ring))

theorem slice_154 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (154 * (2 ^ k) ^ 3) ((154 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 154 60888 7278 k hk (by norm_num) ⟨7611, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 60888 / 8 = 38055 by norm_num, show 21 * 60888 / 4 = 319662 by norm_num]
        exact num_generic 38055 319662 374856438611668984200308925750221948504160000 342303804526359908814384132000 78086028708000 (by norm_num) (fun x => by ring))

theorem slice_155 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (155 * (2 ^ k) ^ 3) ((155 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 155 61016 7323 k hk (by norm_num) ⟨7627, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61016 / 8 = 38135 by norm_num, show 21 * 61016 / 4 = 320334 by norm_num]
        exact num_generic 38135 320334 376345032474023075776900028315653323723616000 343704934176978653742223492000 78414681892000 (by norm_num) (fun x => by ring))

theorem slice_156 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (156 * (2 ^ k) ^ 3) ((156 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 156 61152 7378 k hk (by norm_num) ⟨7644, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61152 / 8 = 38220 by norm_num, show 21 * 61152 / 4 = 321048 by norm_num]
        exact num_generic 38220 321048 377929267427638671582165852889973690514432000 345196493701970562849637440000 78764632128000 (by norm_num) (fun x => by ring))

theorem slice_157 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (157 * (2 ^ k) ^ 3) ((157 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 157 61280 7429 k hk (by norm_num) ⟨7660, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61280 / 8 = 38300 by norm_num, show 21 * 61280 / 4 = 321720 by norm_num]
        exact num_generic 38300 321720 379422757924174504322861718196949058841600000 346603003305007185205249600000 79094708800000 (by norm_num) (fun x => by ring))

theorem slice_158 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (158 * (2 ^ k) ^ 3) ((158 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 158 61408 7476 k hk (by norm_num) ⟨7676, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61408 / 8 = 38380 by norm_num, show 21 * 61408 / 4 = 322392 by norm_num]
        exact num_generic 38380 322392 380918615313489633600174399717755477662720000 348012118157776175208173632000 79425475648000 (by norm_num) (fun x => by ring))

theorem slice_159 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (159 * (2 ^ k) ^ 3) ((159 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 159 61536 7521 k hk (by norm_num) ⟨7692, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61536 / 8 = 38460 by norm_num, show 21 * 61536 / 4 = 323064 by norm_num]
        exact num_generic 38460 323064 382416834858683055066684518722366677175296000 349423836156670908699796032000 79756932672000 (by norm_num) (fun x => by ring))

theorem slice_160 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (160 * (2 ^ k) ^ 3) ((160 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 160 61664 7571 k hk (by norm_num) ⟨7708, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61664 / 8 = 38540 by norm_num, show 21 * 61664 / 4 = 323736 by norm_num]
        exact num_generic 38540 323736 383917411812969792485640152542597384010752000 350838155193695396254989376000 80089079872000 (by norm_num) (fun x => by ring))

theorem slice_161 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (161 * (2 ^ k) ^ 3) ((161 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 161 61792 7615 k hk (by norm_num) ⟨7724, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61792 / 8 = 38620 by norm_num, show 21 * 61792 / 4 = 324408 by norm_num]
        exact num_generic 38620 324408 385420341419680897730956834572103321234432000 352255073156464283182112320000 80421917248000 (by norm_num) (fun x => by ring))

theorem slice_162 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (162 * (2 ^ k) ^ 3) ((162 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 162 61920 7655 k hk (by norm_num) ⟨7740, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 61920 / 8 = 38700 by norm_num, show 21 * 61920 / 4 = 325080 by norm_num]
        exact num_generic 38700 325080 386925618912263450787217554266381208345600000 353674587928202849523009600000 80755444800000 (by norm_num) (fun x => by ring))

theorem slice_163 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (163 * (2 ^ k) ^ 3) ((163 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 163 62048 7704 k hk (by norm_num) ⟨7756, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62048 / 8 = 38780 by norm_num, show 21 * 62048 / 4 = 325752 by norm_num]
        exact num_generic 38780 325752 388433239514280559749672757142768761277440000 355096697387747010053012032000 81089662528000 (by norm_num) (fun x => by ring))

theorem slice_164 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (164 * (2 ^ k) ^ 3) ((164 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 164 62176 7757 k hk (by norm_num) ⟨7772, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62176 / 8 = 38860 by norm_num, show 21 * 62176 / 4 = 326424 by norm_num]
        exact num_generic 38860 326424 389943198439411360824240344780444692397056000 356521399409543314280936512000 81424570432000 (by norm_num) (fun x => by ring))

theorem slice_165 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (165 * (2 ^ k) ^ 3) ((165 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 165 62304 7801 k hk (by norm_num) ⟨7788, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62304 / 8 = 38940 by norm_num, show 21 * 62304 / 4 = 327096 by norm_num]
        exact num_generic 38940 327096 391455490891451018327505674820428710505472000 357948691863648946449086016000 81760168512000 (by norm_num) (fun x => by ring))

theorem slice_166 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (166 * (2 ^ k) ^ 3) ((166 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 166 62432 7847 k hk (by norm_num) ⟨7804, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62432 / 8 = 39020 by norm_num, show 21 * 62432 / 4 = 327768 by norm_num]
        exact num_generic 39020 327768 392970112064310724686721560965581520837632000 359378572615731725533249600000 82096456768000 (by norm_num) (fun x => by ring))

theorem slice_167 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (167 * (2 ^ k) ^ 3) ((167 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 167 62552 7897 k hk (by norm_num) ⟨7819, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62552 / 8 = 39095 by norm_num, show 21 * 62552 / 4 = 328398 by norm_num]
        exact num_generic 39095 328398 394392180082771062080949434406870833518432000 360721434619254538632836740000 82412353828000 (by norm_num) (fun x => by ring))

theorem slice_168 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (168 * (2 ^ k) ^ 3) ((168 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 168 62680 7941 k hk (by norm_num) ⟨7835, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62680 / 8 = 39175 by norm_num, show 21 * 62680 / 4 = 329070 by norm_num]
        exact num_generic 39175 329070 395911299438601184139366611160724424917600000 362156324108598067565028100000 82749979300000 (by norm_num) (fun x => by ring))

theorem slice_169 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (169 * (2 ^ k) ^ 3) ((169 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 169 62800 7984 k hk (by norm_num) ⟨7850, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62800 / 8 = 39250 by norm_num, show 21 * 62800 / 4 = 329700 by norm_num]
        exact num_generic 39250 329700 397337576004018271438005082530935235760000000 363503878028731948989610000000 83067130000000 (by norm_num) (fun x => by ring))

theorem slice_170 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (170 * (2 ^ k) ^ 3) ((170 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 170 62928 8030 k hk (by norm_num) ⟨7866, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 62928 / 8 = 39330 by norm_num, show 21 * 62928 / 4 = 330372 by norm_num]
        exact num_generic 39330 330372 398861175392220453833308181592795880106880000 364943768194851345831132432000 83406092688000 (by norm_num) (fun x => by ring))

theorem slice_171 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (171 * (2 ^ k) ^ 3) ((171 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 171 63048 8073 k hk (by norm_num) ⟨7881, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63048 / 8 = 39405 by norm_num, show 21 * 63048 / 4 = 331002 by norm_num]
        exact num_generic 39405 331002 400291643454710814738994734841859002405440000 366296006459927014556174532000 83724497028000 (by norm_num) (fun x => by ring))

theorem slice_172 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (172 * (2 ^ k) ^ 3) ((172 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 172 63176 8117 k hk (by norm_num) ⟨7897, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63176 / 8 = 39485 by norm_num, show 21 * 63176 / 4 = 331674 by norm_num]
        exact num_generic 39485 331674 401819704652798663399125756938939496181056000 367740889210412695060051012000 84064796932000 (by norm_num) (fun x => by ring))

theorem slice_173 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (173 * (2 ^ k) ^ 3) ((173 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 173 63296 8164 k hk (by norm_num) ⟨7912, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63296 / 8 = 39560 by norm_num, show 21 * 63296 / 4 = 332304 by norm_num]
        exact num_generic 39560 332304 403254347095083785324114159480448110043136000 369097804218831461647005952000 84384454912000 (by norm_num) (fun x => by ring))

theorem slice_174 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (174 * (2 ^ k) ^ 3) ((174 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 174 63416 8214 k hk (by norm_num) ⟨7927, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63416 / 8 = 39635 by norm_num, show 21 * 63416 / 4 = 332934 by norm_num]
        exact num_generic 39635 332934 404691003233406795927426297046283234605216000 370456979429699553890304292000 84704719492000 (by norm_num) (fun x => by ring))

theorem slice_175 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (175 * (2 ^ k) ^ 3) ((175 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 175 63536 8261 k hk (by norm_num) ⟨7942, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63536 / 8 = 39710 by norm_num, show 21 * 63536 / 4 = 333564 by norm_num]
        exact num_generic 39710 333564 406129669036665810381261778966736499143296000 371818413052848120931670032000 85025590672000 (by norm_num) (fun x => by ring))

theorem slice_176 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (176 * (2 ^ k) ^ 3) ((176 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 176 63656 8301 k hk (by norm_num) ⟨7957, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63656 / 8 = 39785 by norm_num, show 21 * 63656 / 4 = 334194 by norm_num]
        exact num_generic 39785 334194 407570340466123810848520592427487418133376000 373182103294717631727627172000 85347068452000 (by norm_num) (fun x => by ring))

theorem slice_177 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (177 * (2 ^ k) ^ 3) ((177 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 177 63776 8344 k hk (by norm_num) ⟨7972, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63776 / 8 = 39860 by norm_num, show 21 * 63776 / 4 = 334824 by norm_num]
        exact num_generic 39860 334824 409013013475408646482803102469603391251456000 374548048358357875049499712000 85669152832000 (by norm_num) (fun x => by ring))

theorem slice_178 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (178 * (2 ^ k) ^ 3) ((178 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 178 63896 8396 k hk (by norm_num) ⟨7987, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 63896 / 8 = 39935 by norm_num, show 21 * 63896 / 4 = 335454 by norm_num]
        exact num_generic 39935 335454 410457684010513033428410051989539703373536000 375916246443427959483411652000 85991843812000 (by norm_num) (fun x => by ring))

theorem slice_179 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (179 * (2 ^ k) ^ 3) ((179 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 179 64016 8445 k hk (by norm_num) ⟨8002, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64016 / 8 = 40010 by norm_num, show 21 * 64016 / 4 = 336084 by norm_num]
        exact num_generic 40010 336084 411904348009794554820342561739139524575616000 377286695746196313430286992000 86315141392000 (by norm_num) (fun x => by ring))

theorem slice_180 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (180 * (2 ^ k) ^ 3) ((180 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 180 64136 8492 k hk (by norm_num) ⟨8017, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64136 / 8 = 40085 by norm_num, show 21 * 64136 / 4 = 336714 by norm_num]
        exact num_generic 40085 336714 413353001403975660784302130325633910133696000 378659394459540685105849732000 86639045572000 (by norm_num) (fun x => by ring))

theorem slice_181 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (181 * (2 ^ k) ^ 3) ((181 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 181 64256 8540 k hk (by norm_num) ⟨8032, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64256 / 8 = 40160 by norm_num, show 21 * 64256 / 4 = 337344 by norm_num]
        exact num_generic 40160 337344 414803640116143668436690634211641800523776000 380034340772948142540623872000 86963556352000 (by norm_num) (fun x => by ring))

theorem slice_182 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (182 * (2 ^ k) ^ 3) ((182 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 182 64376 8590 k hk (by norm_num) ⟨8047, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64376 / 8 = 40235 by norm_num, show 21 * 64376 / 4 = 337974 by norm_num]
        exact num_generic 40235 337974 416256260061750761884610327715170021421856000 381411532872515073579933412000 87288673732000 (by norm_num) (fun x => by ring))

theorem slice_183 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (183 * (2 ^ k) ^ 3) ((183 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 183 64488 8627 k hk (by norm_num) ⟨8061, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64488 / 8 = 40305 by norm_num, show 21 * 64488 / 4 = 338562 by norm_num]
        exact num_generic 40305 338562 417613822580586475369177508135293088520960000 382698936760505832076332132000 87592663908000 (by norm_num) (fun x => by ring))

theorem slice_184 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (184 * (2 ^ k) ^ 3) ((184 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 184 64608 8677 k hk (by norm_num) ⟨8076, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64608 / 8 = 40380 by norm_num, show 21 * 64608 / 4 = 339192 by norm_num]
        exact num_generic 40380 339192 419070261300494865945627807215655601720320000 384080465557284319393837632000 87918954048000 (by norm_num) (fun x => by ring))

theorem slice_185 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (185 * (2 ^ k) ^ 3) ((185 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 185 64728 8724 k hk (by norm_num) ⟨8091, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64728 / 8 = 40455 by norm_num, show 21 * 64728 / 4 = 339822 by norm_num]
        exact num_generic 40455 339822 420528669228455848382571866163218356253280000 385464234799877894082652932000 88245850788000 (by norm_num) (fun x => by ring))

theorem slice_186 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (186 * (2 ^ k) ^ 3) ((186 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 186 64840 8759 k hk (by norm_num) ⟨8105, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64840 / 8 = 40525 by norm_num, show 21 * 64840 / 4 = 340410 by norm_num]
        exact num_generic 40525 340410 421891622994826778848385954174087542926400000 386757772527742053569896900000 88551501700000 (by norm_num) (fun x => by ring))

theorem slice_187 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (187 * (2 ^ k) ^ 3) ((187 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 187 64960 8804 k hk (by norm_num) ⟨8120, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 64960 / 8 = 40600 by norm_num, show 21 * 64960 / 4 = 341040 by norm_num]
        exact num_generic 40600 341040 423353826384502294928474478857183887974400000 388145868114678949179654400000 88879571200000 (by norm_num) (fun x => by ring))

theorem slice_188 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (188 * (2 ^ k) ^ 3) ((188 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 188 65072 8845 k hk (by norm_num) ⟨8134, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65072 / 8 = 40670 by norm_num, show 21 * 65072 / 4 = 341628 by norm_num]
        exact num_generic 40670 341628 424720315385524272073583894169165416252032000 389443440568138790892555280000 89186316688000 (by norm_num) (fun x => by ring))

theorem slice_189 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (189 * (2 ^ k) ^ 3) ((189 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 189 65192 8892 k hk (by norm_num) ⟨8149, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65192 / 8 = 40745 by norm_num, show 21 * 65192 / 4 = 342258 by norm_num]
        exact num_generic 40745 342258 426186298802356804392031255711707267010432000 390835855645098555133619620000 89515558948000 (by norm_num) (fun x => by ring))

theorem slice_190 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (190 * (2 ^ k) ^ 3) ((190 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 190 65304 8930 k hk (by norm_num) ⟨8163, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65304 / 8 = 40815 by norm_num, show 21 * 65304 / 4 = 342846 by norm_num]
        exact num_generic 40815 342846 427556308606694805794257620926484572309472000 392137456415353911883176516000 89823399012000 (by norm_num) (fun x => by ring))

theorem slice_191 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (191 * (2 ^ k) ^ 3) ((191 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 191 65416 8970 k hk (by norm_num) ⟨8177, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65416 / 8 = 40885 by norm_num, show 21 * 65416 / 4 = 343434 by norm_num]
        exact num_generic 40885 343434 428928012928852818907686575975326704673216000 393440999589739382788188292000 90131767492000 (by norm_num) (fun x => by ring))

theorem slice_192 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (192 * (2 ^ k) ^ 3) ((192 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 192 65536 9014 k hk (by norm_num) ⟨8192, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65536 / 8 = 40960 by norm_num, show 21 * 65536 / 4 = 344064 by norm_num]
        exact num_generic 40960 344064 430399572685775528875779996318536141111296000 394839806758895662800044032000 90462748672000 (by norm_num) (fun x => by ring))

theorem slice_193 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (193 * (2 ^ k) ^ 3) ((193 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 193 65648 9055 k hk (by norm_num) ⟨8206, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65648 / 8 = 41030 by norm_num, show 21 * 65648 / 4 = 344652 by norm_num]
        exact num_generic 41030 344652 431774776318276201101674129759419341658240000 396147368705279089686182032000 90772211728000 (by norm_num) (fun x => by ring))

theorem slice_194 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (194 * (2 ^ k) ^ 3) ((194 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 194 65760 9098 k hk (by norm_num) ⟨8220, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65760 / 8 = 41100 by norm_num, show 21 * 65760 / 4 = 345240 by norm_num]
        exact num_generic 41100 345240 433151664065350286607946409010977311718400000 397456868435823068955278400000 91082203200000 (by norm_num) (fun x => by ring))

theorem slice_195 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (195 * (2 ^ k) ^ 3) ((195 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 195 65872 9139 k hk (by norm_num) ⟨8234, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65872 / 8 = 41170 by norm_num, show 21 * 65872 / 4 = 345828 by norm_num]
        exact num_generic 41170 345828 434530232528099714472841871725781157212032000 398768304441113641930788880000 91392723088000 (by norm_num) (fun x => by ring))

theorem slice_196 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (196 * (2 ^ k) ^ 3) ((196 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 196 65984 9184 k hk (by norm_num) ⟨8248, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 65984 / 8 = 41240 by norm_num, show 21 * 65984 / 4 = 346416 by norm_num]
        exact num_generic 41240 346416 435910478301832610916625224014527040806912000 400081675209163884602941696000 91703771392000 (by norm_num) (fun x => by ring))

theorem slice_197 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (197 * (2 ^ k) ^ 3) ((197 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 197 66096 9227 k hk (by norm_num) ⟨8262, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66096 / 8 = 41310 by norm_num, show 21 * 66096 / 4 = 347004 by norm_num]
        exact num_generic 41310 347004 437292397976063299301580840446036181918336000 401396979225413907628737552000 92015348112000 (by norm_num) (fun x => by ring))

theorem slice_198 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (198 * (2 ^ k) ^ 3) ((198 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 198 66208 9272 k hk (by norm_num) ⟨8276, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66208 / 8 = 41380 by norm_num, show 21 * 66208 / 4 = 347592 by norm_num]
        exact num_generic 41380 347592 438675988134512300132012764047254856709120000 402714214972730856331949632000 92327453248000 (by norm_num) (fun x => by ring))

theorem slice_199 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (199 * (2 ^ k) ^ 3) ((199 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 199 66320 9313 k hk (by norm_num) ⟨8290, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66320 / 8 = 41450 by norm_num, show 21 * 66320 / 4 = 348180 by norm_num]
        exact num_generic 41450 348180 440061245355106331054244706303254398089600000 404033380931408910703123600000 92640086800000 (by norm_num) (fun x => by ring))

end Tetrahedral
