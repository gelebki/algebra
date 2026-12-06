import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_250 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (250 * (2 ^ k) ^ 3) ((250 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 250 71560 11294 k hk (by norm_num) ⟨8945, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71560 / 8 = 44725 by norm_num, show 21 * 71560 / 4 = 375690 by norm_num]
        exact num_generic 44725 375690 506671491675269606752795548129684771582400000 467880970725028943985184900000 107857557700000 (by norm_num) (fun x => by ring))

theorem slice_251 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (251 * (2 ^ k) ^ 3) ((251 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 251 71656 11325 k hk (by norm_num) ⟨8957, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71656 / 8 = 44785 by norm_num, show 21 * 71656 / 4 = 376194 by norm_num]
        exact num_generic 44785 376194 507923529915469952263401571091635192005376000 469089069784821639703683172000 108147140452000 (by norm_num) (fun x => by ring))

theorem slice_252 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (252 * (2 ^ k) ^ 3) ((252 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 252 71752 11364 k hk (by norm_num) ⟨8969, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71752 / 8 = 44845 by norm_num, show 21 * 71752 / 4 = 376698 by norm_num]
        exact num_generic 44845 376698 509176665499955624408220120718534243450432000 470298530366101807750547140000 108437111428000 (by norm_num) (fun x => by ring))

theorem slice_253 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (253 * (2 ^ k) ^ 3) ((253 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 253 71848 11400 k hk (by norm_num) ⟨8981, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71848 / 8 = 44905 by norm_num, show 21 * 71848 / 4 = 377202 by norm_num]
        exact num_generic 44905 377202 510430896092853272612448882157744320211840000 471509351431533297559194532000 108727470628000 (by norm_num) (fun x => by ring))

theorem slice_254 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (254 * (2 ^ k) ^ 3) ((254 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 254 71936 11435 k hk (by norm_num) ⟨8992, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71936 / 8 = 44960 by norm_num, show 21 * 71936 / 4 = 377664 by norm_num]
        exact num_generic 44960 377664 511581567406533948697225833053201113808896000 472620465001928522208120832000 108993974272000 (by norm_num) (fun x => by ring))

theorem slice_255 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (255 * (2 ^ k) ^ 3) ((255 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 255 72032 11470 k hk (by norm_num) ⟨9004, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72032 / 8 = 45020 by norm_num, show 21 * 72032 / 4 = 378168 by norm_num]
        exact num_generic 45020 378168 512837890225051753456333297387026323909632000 473833890757416659336756800000 109285077568000 (by norm_num) (fun x => by ring))

theorem slice_256 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (256 * (2 ^ k) ^ 3) ((256 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 256 72128 11509 k hk (by norm_num) ⟨9016, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72128 / 8 = 45080 by norm_num, show 21 * 72128 / 4 = 378672 by norm_num]
        exact num_generic 45080 378672 514095301221154777249031683671085910548480000 475048673963559661076914432000 109576569088000 (by norm_num) (fun x => by ring))

theorem slice_257 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (257 * (2 ^ k) ^ 3) ((257 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 257 72224 11539 k hk (by norm_num) ⟨9028, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72224 / 8 = 45140 by norm_num, show 21 * 72224 / 4 = 379176 by norm_num]
        exact num_generic 45140 379176 515353798046720880118132936566879205983232000 476264813577581821663567936000 109868448832000 (by norm_num) (fun x => by ring))

theorem slice_258 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (258 * (2 ^ k) ^ 3) ((258 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 258 72312 11573 k hk (by norm_num) ⟨9039, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72312 / 8 = 45195 by norm_num, show 21 * 72312 / 4 = 379638 by norm_num]
        exact num_generic 45195 379638 516508371999768011588007449838318956473632000 477380798898647533770009060000 110136346308000 (by norm_num) (fun x => by ring))

theorem slice_259 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (259 * (2 ^ k) ^ 3) ((259 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 259 72408 11610 k hk (by norm_num) ⟨9051, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72408 / 8 = 45255 by norm_num, show 21 * 72408 / 4 = 380142 by norm_num]
        exact num_generic 45255 380142 517768943423731817583374295761232789210720000 478599535374667050482256132000 110428970148000 (by norm_num) (fun x => by ring))

theorem slice_260 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (260 * (2 ^ k) ^ 3) ((260 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 260 72504 11650 k hk (by norm_num) ⟨9063, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72504 / 8 = 45315 by norm_num, show 21 * 72504 / 4 = 380646 by norm_num]
        exact num_generic 45315 380646 519030593810606309930699642016703084359072000 479819625209203899561943716000 110721982212000 (by norm_num) (fun x => by ring))

theorem slice_261 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (261 * (2 ^ k) ^ 3) ((261 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 261 72592 11678 k hk (by norm_num) ⟨9074, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72592 / 8 = 45370 by norm_num, show 21 * 72592 / 4 = 381108 by norm_num]
        exact num_generic 45370 381108 520188052488320243020131501655117345666432000 480939228883502139324779920000 110990917648000 (by norm_num) (fun x => by ring))

theorem slice_262 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (262 * (2 ^ k) ^ 3) ((262 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 262 72688 11714 k hk (by norm_num) ⟨9086, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72688 / 8 = 45430 by norm_num, show 21 * 72688 / 4 = 381612 by norm_num]
        exact num_generic 45430 381612 521451764287204663841557630289350742162560000 482161909724103816908255632000 111284673808000 (by norm_num) (fun x => by ring))

theorem slice_263 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (263 * (2 ^ k) ^ 3) ((263 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 263 72776 11744 k hk (by norm_num) ⟨9097, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72776 / 8 = 45485 by norm_num, show 21 * 72776 / 4 = 382074 by norm_num]
        exact num_generic 45485 382074 522611108610814340724711738263138349307456000 483283886719029271489430212000 111554291332000 (by norm_num) (fun x => by ring))

theorem slice_264 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (264 * (2 ^ k) ^ 3) ((264 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 264 72872 11783 k hk (by norm_num) ⟨9109, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72872 / 8 = 45545 by norm_num, show 21 * 72872 / 4 = 382578 by norm_num]
        exact num_generic 45545 382578 523876873128603867829737675565636725212032000 484509154705181725946345380000 111848791588000 (by norm_num) (fun x => by ring))

theorem slice_265 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (265 * (2 ^ k) ^ 3) ((265 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 265 72960 11821 k hk (by norm_num) ⟨9120, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 72960 / 8 = 45600 by norm_num, show 21 * 72960 / 4 = 383040 by norm_num]
        exact num_generic 45600 383040 525038095119337391162204104452831667814400000 485633501477447887880294400000 112119091200000 (by norm_num) (fun x => by ring))

theorem slice_266 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (266 * (2 ^ k) ^ 3) ((266 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 266 73056 11852 k hk (by norm_num) ⟨9132, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73056 / 8 = 45660 by norm_num, show 21 * 73056 / 4 = 383544 by norm_num]
        exact num_generic 45660 383544 526305903640907252535345527940712758782976000 486861352738858245461585472000 112414335552000 (by norm_num) (fun x => by ring))

theorem slice_267 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (267 * (2 ^ k) ^ 3) ((267 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 267 73144 11887 k hk (by norm_num) ⟨9143, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73144 / 8 = 45715 by norm_num, show 21 * 73144 / 4 = 384006 by norm_num]
        exact num_generic 45715 384006 527468995299807770966479613944663562591392000 487988065736214687007256356000 112685317252000 (by norm_num) (fun x => by ring))

theorem slice_268 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (268 * (2 ^ k) ^ 3) ((268 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 268 73240 11920 k hk (by norm_num) ⟨9155, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73240 / 8 = 45775 by norm_num, show 21 * 73240 / 4 = 384510 by norm_num]
        exact num_generic 45775 384510 528738839088013244767268852362660961874400000 489218496392811251845144900000 112981305700000 (by norm_num) (fun x => by ring))

theorem slice_269 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (269 * (2 ^ k) ^ 3) ((269 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 269 73328 11957 k hk (by norm_num) ⟨9166, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73328 / 8 = 45830 by norm_num, show 21 * 73328 / 4 = 384972 by norm_num]
        exact num_generic 45830 384972 529903792395938952940191195312030688766080000 490347572054043624985996432000 113252969488000 (by norm_num) (fun x => by ring))

theorem slice_270 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (270 * (2 ^ k) ^ 3) ((270 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 270 73416 11989 k hk (by norm_num) ⟨9177, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73416 / 8 = 45885 by norm_num, show 21 * 73416 / 4 = 385434 by norm_num]
        exact num_generic 45885 385434 531069633217107985900109145123339684945216000 491477776423458978844724292000 113524959492000 (by norm_num) (fun x => by ring))

theorem slice_271 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (271 * (2 ^ k) ^ 3) ((271 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 271 73512 12023 k hk (by norm_num) ⟨9189, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73512 / 8 = 45945 by norm_num, show 21 * 73512 / 4 = 385938 by norm_num]
        exact num_generic 45945 385938 532342469609239506054773691981260095189632000 492712012970905915537991460000 113822047908000 (by norm_num) (fun x => by ring))

theorem slice_272 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (272 * (2 ^ k) ^ 3) ((272 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 272 73600 12059 k hk (by norm_num) ⟨9200, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73600 / 8 = 46000 by norm_num, show 21 * 73600 / 4 = 386400 by norm_num]
        exact num_generic 46000 386400 533510160188076238735456929964725821440000000 493844574723373649203840000000 114094720000000 (by norm_num) (fun x => by ring))

theorem slice_273 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (273 * (2 ^ k) ^ 3) ((273 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 273 73688 12093 k hk (by norm_num) ⟨9211, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73688 / 8 = 46055 by norm_num, show 21 * 73688 / 4 = 386862 by norm_num]
        exact num_generic 46055 386862 534678732582437452445103958490424818750560000 494978262653728904315248132000 114367718308000 (by norm_num) (fun x => by ring))

theorem slice_274 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (274 * (2 ^ k) ^ 3) ((274 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 274 73784 12125 k hk (by norm_num) ⟨9223, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73784 / 8 = 46115 by norm_num, show 21 * 73784 / 4 = 387366 by norm_num]
        exact num_generic 46115 387366 535954542366352140827387771982978593041312000 496216296560120862590296996000 114665906692000 (by norm_num) (fun x => by ring))

theorem slice_275 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (275 * (2 ^ k) ^ 3) ((275 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 275 73872 12158 k hk (by norm_num) ⟨9234, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73872 / 8 = 46170 by norm_num, show 21 * 73872 / 4 = 387828 by norm_num]
        exact num_generic 46170 387828 537124952582914288563417280117144157212032000 497352336573116492339924880000 114939587088000 (by norm_num) (fun x => by ring))

theorem slice_276 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (276 * (2 ^ k) ^ 3) ((276 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 276 73960 12193 k hk (by norm_num) ⟨9245, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 73960 / 8 = 46225 by norm_num, show 21 * 73960 / 4 = 388290 by norm_num]
        exact num_generic 46225 388290 538296238896186333030945795617545356294400000 498489500224335793515436900000 115213593700000 (by norm_num) (fun x => by ring))

theorem slice_277 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (277 * (2 ^ k) ^ 3) ((277 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 277 74048 12224 k hk (by norm_num) ⟨9256, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74048 / 8 = 46280 by norm_num, show 21 * 74048 / 4 = 388752 by norm_num]
        exact num_generic 46280 388752 539468399451446950431736736992179338813440000 499627786690117038939212032000 115487926528000 (by norm_num) (fun x => by ring))

theorem slice_278 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (278 * (2 ^ k) ^ 3) ((278 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 278 74136 12260 k hk (by norm_num) ⟨9267, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74136 / 8 = 46335 by norm_num, show 21 * 74136 / 4 = 389214 by norm_num]
        exact num_generic 46335 389214 540641432391766698796903532273600962473696000 500767195145817899979969732000 115762585572000 (by norm_num) (fun x => by ring))

theorem slice_279 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (279 * (2 ^ k) ^ 3) ((279 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 279 74224 12297 k hk (by norm_num) ⟨9278, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74224 / 8 = 46390 by norm_num, show 21 * 74224 / 4 = 389676 by norm_num]
        exact num_generic 46390 389676 541815335858008017986909619018922794159232000 501907724765815446552769936000 116037570832000 (by norm_num) (fun x => by ring))

theorem slice_280 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (280 * (2 ^ k) ^ 3) ((280 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 280 74312 12328 k hk (by norm_num) ⟨9289, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74312 / 8 = 46445 by norm_num, show 21 * 74312 / 4 = 390138 by norm_num]
        exact num_generic 46445 390138 542990107988825229691568444309815109933632000 503049374723506147119013060000 116312882308000 (by norm_num) (fun x => by ring))

theorem slice_281 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (281 * (2 ^ k) ^ 3) ((281 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 281 74400 12357 k hk (by norm_num) ⟨9300, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74400 / 8 = 46500 by norm_num, show 21 * 74400 / 4 = 390600 by norm_num]
        exact num_generic 46500 390600 544165746920664537430043464752505895040000000 504192144191305868686440000000 116588520000000 (by norm_num) (fun x => by ring))

theorem slice_282 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (282 * (2 ^ k) ^ 3) ((282 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 282 74488 12392 k hk (by norm_num) ⟨9311, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74488 / 8 = 46555 by norm_num, show 21 * 74488 / 4 = 391062 by norm_num]
        exact num_generic 46555 391062 545342250787764026550848146477780843900960000 505336032340649876809132132000 116864483908000 (by norm_num) (fun x => by ring))

theorem slice_283 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (283 * (2 ^ k) ^ 3) ((283 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 283 74576 12425 k hk (by norm_num) ⟨9322, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74576 / 8 = 46610 by norm_num, show 21 * 74576 / 4 = 391524 by norm_num]
        exact num_generic 46610 391524 546519617722153664231845965140983360118656000 506481038341992835587511312000 117140774032000 (by norm_num) (fun x => by ring))

theorem slice_284 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (284 * (2 ^ k) ^ 3) ((284 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 284 74664 12462 k hk (by norm_num) ⟨9333, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74664 / 8 = 46665 by norm_num, show 21 * 74664 / 4 = 391986 by norm_num]
        exact num_generic 46665 391986 547697845853655299480250405922014556474752000 507627161364808807668339876000 117417390372000 (by norm_num) (fun x => by ring))

theorem slice_285 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (285 * (2 ^ k) ^ 3) ((285 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 285 74752 12501 k hk (by norm_num) ⟨9344, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74752 / 8 = 46720 by norm_num, show 21 * 74752 / 4 = 392448 by norm_num]
        exact num_generic 46720 392448 548876933309882663132624963525333254930432000 508774400577591254244720640000 117694332928000 (by norm_num) (fun x => by ring))

theorem slice_286 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (286 * (2 ^ k) ^ 3) ((286 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 286 74840 12528 k hk (by norm_num) ⟨9355, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74840 / 8 = 46775 by norm_num, show 21 * 74840 / 4 = 392910 by norm_num]
        exact num_generic 46775 392910 550056878216241367854883142179955986626400000 509922755147853035056096900000 117971601700000 (by norm_num) (fun x => by ring))

theorem slice_287 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (287 * (2 ^ k) ^ 3) ((287 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 287 74928 12563 k hk (by norm_num) ⟨9366, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 74928 / 8 = 46830 by norm_num, show 21 * 74928 / 4 = 393372 by norm_num]
        exact num_generic 46830 393372 551237678695928908142288455639456991882880000 511072224242126408388252432000 118249196688000 (by norm_num) (fun x => by ring))

theorem slice_288 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (288 * (2 ^ k) ^ 3) ((288 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 288 75016 12592 k hk (by norm_num) ⟨9377, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75016 / 8 = 46885 by norm_num, show 21 * 75016 / 4 = 393834 by norm_num]
        exact num_generic 46885 393834 552419332869934660319454427181968220199616000 512222807025963031073311492000 118527117892000 (by norm_num) (fun x => by ring))

theorem slice_289 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (289 * (2 ^ k) ^ 3) ((289 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 289 75104 12619 k hk (by norm_num) ⟨9388, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75104 / 8 = 46940 by norm_num, show 21 * 75104 / 4 = 394296 by norm_num]
        exact num_generic 46940 394296 553601838857039882540344589610179330255872000 513374502663933958489738816000 118805365312000 (by norm_num) (fun x => by ring))

theorem slice_290 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (290 * (2 ^ k) ^ 3) ((290 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 290 75192 12648 k hk (by norm_num) ⟨9399, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75192 / 8 = 46995 by norm_num, show 21 * 75192 / 4 = 394758 by norm_num]
        exact num_generic 46995 394758 554785194773817714788272485251337689910432000 514527310319629644562339620000 119083938948000 (by norm_num) (fun x => by ring))

theorem slice_291 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (291 * (2 ^ k) ^ 3) ((291 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 291 75272 12675 k hk (by norm_num) ⟨9409, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75272 / 8 = 47045 by norm_num, show 21 * 75272 / 4 = 395178 by norm_num]
        exact num_generic 47045 395178 555861708835589369691163793741309342372032000 515576281548789578392306180000 119337470788000 (by norm_num) (fun x => by ring))

theorem slice_292 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (292 * (2 ^ k) ^ 3) ((292 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 292 75360 12713 k hk (by norm_num) ⟨9420, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75360 / 8 = 47100 by norm_num, show 21 * 75360 / 4 = 395640 by norm_num]
        exact num_generic 47100 395640 557046682107377066963268532662614328806400000 516731209821274410107726400000 119616667200000 (by norm_num) (fun x => by ring))

theorem slice_293 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (293 * (2 ^ k) ^ 3) ((293 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 293 75448 12747 k hk (by norm_num) ⟨9431, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75448 / 8 = 47155 by norm_num, show 21 * 75448 / 4 = 396102 by norm_num]
        exact num_generic 47155 396102 558232499817222167425379380433947369812640000 517887247672716942474474532000 119896189828000 (by norm_num) (fun x => by ring))

theorem slice_294 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (294 * (2 ^ k) ^ 3) ((294 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 294 75536 12782 k hk (by norm_num) ⟨9442, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75536 / 8 = 47210 by norm_num, show 21 * 75536 / 4 = 396564 by norm_num]
        exact num_generic 47210 396564 559419160073066076393723552978554150951296000 519044394262874369189414032000 120176038672000 (by norm_num) (fun x => by ring))

theorem slice_295 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (295 * (2 ^ k) ^ 3) ((295 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 295 75616 12816 k hk (by norm_num) ⟨9452, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75616 / 8 = 47260 by norm_num, show 21 * 75616 / 4 = 396984 by norm_num]
        exact num_generic 47260 396984 560498671664859646584396918367750298070016000 520097307129261246254704192000 120430729792000 (by norm_num) (fun x => by ring))

theorem slice_296 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (296 * (2 ^ k) ^ 3) ((296 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 296 75704 12849 k hk (by norm_num) ⟨9463, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75704 / 8 = 47315 by norm_num, show 21 * 75704 / 4 = 397446 by norm_num]
        exact num_generic 47315 397446 561686935155639775953390462942014896576672000 521256568065635470746906916000 120711201412000 (by norm_num) (fun x => by ring))

theorem slice_297 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (297 * (2 ^ k) ^ 3) ((297 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 297 75792 12873 k hk (by norm_num) ⟨9474, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75792 / 8 = 47370 by norm_num, show 21 * 75792 / 4 = 397908 by norm_num]
        exact num_generic 47370 397908 562876035675693006141880031114992782594432000 522416935290806229101170320000 120991999248000 (by norm_num) (fun x => by ring))

theorem slice_298 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (298 * (2 ^ k) ^ 3) ((298 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 298 75872 12901 k hk (by norm_num) ⟨9484, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75872 / 8 = 47420 by norm_num, show 21 * 75872 / 4 = 398328 by norm_num]
        exact num_generic 47420 398328 563957760896848436454405875552817927212032000 523472773878842578063458880000 121247553088000 (by norm_num) (fun x => by ring))

theorem slice_299 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (299 * (2 ^ k) ^ 3) ((299 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 299 75960 12922 k hk (by norm_num) ⟨9495, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 75960 / 8 = 47475 by norm_num, show 21 * 75960 / 4 = 398790 by norm_num]
        exact num_generic 47475 398790 565148454102069510031652869942896439754400000 524635250765191831546596900000 121528973700000 (by norm_num) (fun x => by ring))

end Tetrahedral
