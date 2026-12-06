import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_200 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (200 * (2 ^ k) ^ 3) ((200 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 200 66432 9354 k hk (by norm_num) ⟨8304, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66432 / 8 = 41520 by norm_num, show 21 * 66432 / 4 = 348768 by norm_num]
        exact num_generic 41520 348768 441448166209978306856620047157231195717632000 405354475579169285399577600000 92953248768000 (by norm_num) (fun x => by ring))

theorem slice_201 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (201 * (2 ^ k) ^ 3) ((201 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 201 66544 9395 k hk (by norm_num) ⟨8318, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66544 / 8 = 41590 by norm_num, show 21 * 66544 / 4 = 349356 by norm_num]
        exact num_generic 41590 349356 442836747265467339469501835010506695998592000 406677497391160229745402256000 93266939152000 (by norm_num) (fun x => by ring))

theorem slice_202 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (202 * (2 ^ k) ^ 3) ((202 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 202 66648 9436 k hk (by norm_num) ⟨8331, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66648 / 8 = 41655 by norm_num, show 21 * 66648 / 4 = 349902 by norm_num]
        exact num_generic 41655 349902 444127627510736376691356676896910051686240000 407907741908670964256294532000 93558696228000 (by norm_num) (fun x => by ring))

theorem slice_203 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (203 * (2 ^ k) ^ 3) ((203 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 203 66760 9482 k hk (by norm_num) ⟨8345, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66760 / 8 = 41725 by norm_num, show 21 * 66760 / 4 = 350490 by norm_num]
        exact num_generic 41725 350490 445519400663687008607528539553739719598400000 409234476078869923499320900000 93873405700000 (by norm_num) (fun x => by ring))

theorem slice_204 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (204 * (2 ^ k) ^ 3) ((204 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 204 66872 9524 k hk (by norm_num) ⟨8359, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66872 / 8 = 41795 by norm_num, show 21 * 66872 / 4 = 351078 by norm_num]
        exact num_generic 41795 351078 446912823928204378587551573540962537712032000 410563132932861068201993380000 94188643588000 (by norm_num) (fun x => by ring))

theorem slice_205 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (205 * (2 ^ k) ^ 3) ((205 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 205 66976 9563 k hk (by norm_num) ⟨8372, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 66976 / 8 = 41860 by norm_num, show 21 * 66976 / 4 = 351624 by norm_num]
        exact num_generic 41860 351624 448208191461779124471518960364383969760256000 411798605970964525962306112000 94481837632000 (by norm_num) (fun x => by ring))

theorem slice_206 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (206 * (2 ^ k) ^ 3) ((206 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 206 67088 9608 k hk (by norm_num) ⟨8386, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67088 / 8 = 41930 by norm_num, show 21 * 67088 / 4 = 352212 by norm_num]
        exact num_generic 41930 352212 449604787318387848869673041208591273189760000 413130966521039225678207632000 94798094608000 (by norm_num) (fun x => by ring))

theorem slice_207 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (207 * (2 ^ k) ^ 3) ((207 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 207 67200 9655 k hk (by norm_num) ⟨8400, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67200 / 8 = 42000 by norm_num, show 21 * 67200 / 4 = 352800 by norm_num]
        exact num_generic 42000 352800 451003023147822265012242725255654645760000000 414465245252400610719360000000 95114880000000 (by norm_num) (fun x => by ring))

theorem slice_208 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (208 * (2 ^ k) ^ 3) ((208 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 208 67304 9699 k hk (by norm_num) ⟨8413, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67304 / 8 = 42065 by norm_num, show 21 * 67304 / 4 = 353346 by norm_num]
        exact num_generic 42065 353346 452302850398534466046796341648863214345472000 415705934567038467384028516000 95409511012000 (by norm_num) (fun x => by ring))

theorem slice_209 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (209 * (2 ^ k) ^ 3) ((209 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 209 67408 9742 k hk (by norm_num) ⟨8426, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67408 / 8 = 42130 by norm_num, show 21 * 67408 / 4 = 353892 by norm_num]
        exact num_generic 42130 353892 453604085927129617024482658086635089870720000 416948275256726923135343632000 95704597648000 (by norm_num) (fun x => by ring))

theorem slice_210 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (210 * (2 ^ k) ^ 3) ((210 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 210 67520 9784 k hk (by norm_num) ⟨8440, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67520 / 8 = 42200 by norm_num, show 21 * 67520 / 4 = 354480 by norm_num]
        exact num_generic 42200 354480 455006988234358975075656913359947830681600000 418288025997811756231225600000 96022892800000 (by norm_num) (fun x => by ring))

theorem slice_211 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (211 * (2 ^ k) ^ 3) ((211 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 211 67624 9819 k hk (by norm_num) ⟨8453, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67624 / 8 = 42265 by norm_num, show 21 * 67624 / 4 = 355026 by norm_num]
        exact num_generic 42265 355026 456311139728786023340942505084406089058432000 419533792505618940124940836000 96318925732000 (by norm_num) (fun x => by ring))

theorem slice_212 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (212 * (2 ^ k) ^ 3) ((212 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 212 67736 9863 k hk (by norm_num) ⟨8467, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67736 / 8 = 42335 by norm_num, show 21 * 67736 / 4 = 355614 by norm_num]
        exact num_generic 42335 355614 457717175811425548634566481414734455376096000 420877229704718050819412932000 96638239972000 (by norm_num) (fun x => by ring))

theorem slice_213 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (213 * (2 ^ k) ^ 3) ((213 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 213 67840 9903 k hk (by norm_num) ⟨8480, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67840 / 8 = 42400 by norm_num, show 21 * 67840 / 4 = 356160 by norm_num]
        exact num_generic 42400 356160 459024231199110935638339208521916573286400000 422126416669344310382694400000 96935219200000 (by norm_num) (fun x => by ring))

theorem slice_214 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (214 * (2 ^ k) ^ 3) ((214 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 214 67944 9942 k hk (by norm_num) ⟨8493, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 67944 / 8 = 42465 by norm_num, show 21 * 67944 / 4 = 356706 by norm_num]
        exact num_generic 42465 356706 460332680440520741040283491837789079329792000 423377248603408004006781156000 97232654052000 (by norm_num) (fun x => by ring))

theorem slice_215 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (215 * (2 ^ k) ^ 3) ((215 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 215 68048 9978 k hk (by norm_num) ⟨8506, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68048 / 8 = 42530 by norm_num, show 21 * 68048 / 4 = 357252 by norm_num]
        exact num_generic 42530 357252 461642520723683801007279491748694568045440000 424629724258143079423862032000 97530544528000 (by norm_num) (fun x => by ring))

theorem slice_216 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (216 * (2 ^ k) ^ 3) ((216 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 216 68160 10018 k hk (by norm_num) ⟨8520, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68160 / 8 = 42600 by norm_num, show 21 * 68160 / 4 = 357840 by norm_num]
        exact num_generic 42600 357840 463054670383365445616222365915046087270400000 425980381003245072376070400000 97851859200000 (by norm_num) (fun x => by ring))

theorem slice_217 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (217 * (2 ^ k) ^ 3) ((217 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 217 68264 10056 k hk (by norm_num) ⟨8533, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68264 / 8 = 42665 by norm_num, show 21 * 68264 / 4 = 358386 by norm_num]
        exact num_generic 42665 358386 464367390749545806184459995367588173895552000 427236266540928094496813476000 98150695972000 (by norm_num) (fun x => by ring))

theorem slice_218 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (218 * (2 ^ k) ^ 3) ((218 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 218 68368 10097 k hk (by norm_num) ⟨8546, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68368 / 8 = 42730 by norm_num, show 21 * 68368 / 4 = 358932 by norm_num]
        exact num_generic 42730 358932 465681493478243019089016469604379833891200000 428493791944927262442892432000 98449988368000 (by norm_num) (fun x => by ring))

theorem slice_219 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (219 * (2 ^ k) ^ 3) ((219 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 219 68472 10143 k hk (by norm_num) ⟨8559, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68472 / 8 = 42795 by norm_num, show 21 * 68472 / 4 = 359478 by norm_num]
        exact num_generic 42795 359478 466996975739924586714335261562069256672032000 429752955958677725103140580000 98749736388000 (by norm_num) (fun x => by ring))

theorem slice_220 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (220 * (2 ^ k) ^ 3) ((220 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 220 68576 10182 k hk (by norm_num) ⟨8572, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68576 / 8 = 42860 by norm_num, show 21 * 68576 / 4 = 360024 by norm_num]
        exact num_generic 42860 360024 468313834700750514479356505746247513414656000 431013757323701718442549312000 99049940032000 (by norm_num) (fun x => by ring))

theorem slice_221 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (221 * (2 ^ k) ^ 3) ((221 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 221 68680 10225 k hk (by norm_num) ⟨8585, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68680 / 8 = 42925 by norm_num, show 21 * 68680 / 4 = 360570 by norm_num]
        exact num_generic 42925 360570 469632067522573310837516998231448557057600000 432276194779608565502268100000 99350599300000 (by norm_num) (fun x => by ring))

theorem slice_222 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (222 * (2 ^ k) ^ 3) ((222 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 222 68784 10260 k hk (by norm_num) ⟨8598, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68784 / 8 = 42990 by norm_num, show 21 * 68784 / 4 = 361116 by norm_num]
        exact num_generic 42990 361116 470951671362937987276750196661149222301312000 433540267064094676399604496000 99651714192000 (by norm_num) (fun x => by ring))

theorem slice_223 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (223 * (2 ^ k) ^ 3) ((223 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 223 68888 10295 k hk (by norm_num) ⟨8611, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68888 / 8 = 43055 by norm_num, show 21 * 68888 / 4 = 361662 by norm_num]
        exact num_generic 43055 361662 472272643375082058319486220247769225608160000 434805972912943548328024132000 99953284708000 (by norm_num) (fun x => by ring))

theorem slice_224 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (224 * (2 ^ k) ^ 3) ((224 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 224 68984 10338 k hk (by norm_num) ⟨8623, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 68984 / 8 = 43115 by norm_num, show 21 * 68984 / 4 = 362166 by norm_num]
        exact num_generic 43115 362166 473493214043594765748644678096582757850912000 435975765587680417371732196000 100232061892000 (by norm_num) (fun x => by ring))

theorem slice_225 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (225 * (2 ^ k) ^ 3) ((225 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 225 69088 10378 k hk (by norm_num) ⟨8636, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69088 / 8 = 43180 by norm_num, show 21 * 69088 / 4 = 362712 by norm_num]
        exact num_generic 43180 362712 474816809138227028133832210374094760565760000 437244609346155592743917632000 100534508608000 (by norm_num) (fun x => by ring))

theorem slice_226 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (226 * (2 ^ k) ^ 3) ((226 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 226 69192 10415 k hk (by norm_num) ⟨8649, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69192 / 8 = 43245 by norm_num, show 21 * 69192 / 4 = 363258 by norm_num]
        exact num_generic 43245 363258 476141764058634943196532887046638482170432000 438515082962623321989607620000 100837410948000 (by norm_num) (fun x => by ring))

theorem slice_227 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (227 * (2 ^ k) ^ 3) ((227 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 227 69296 10449 k hk (by norm_num) ⟨8662, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69296 / 8 = 43310 by norm_num, show 21 * 69296 / 4 = 363804 by norm_num]
        exact num_generic 43310 363804 477468075941157383517586807327871098347136000 439787185165362597754887952000 101140768912000 (by norm_num) (fun x => by ring))

theorem slice_228 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (228 * (2 ^ k) ^ 3) ((228 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 228 69392 10486 k hk (by norm_num) ⟨8674, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69392 / 8 = 43370 by norm_num, show 21 * 69392 / 4 = 364308 by norm_num]
        exact num_generic 43370 364308 478693565756767686752100737402436194818432000 440962877741853363950949520000 101421196048000 (by norm_num) (fun x => by ring))

theorem slice_229 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (229 * (2 ^ k) ^ 3) ((229 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 229 69496 10529 k hk (by norm_num) ⟨8687, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69496 / 8 = 43435 by norm_num, show 21 * 69496 / 4 = 364854 by norm_num]
        exact num_generic 43435 364854 480022479117234309779932358666944828123936000 442238108259874065194074852000 101725430212000 (by norm_num) (fun x => by ring))

theorem slice_230 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (230 * (2 ^ k) ^ 3) ((230 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 230 69600 10565 k hk (by norm_num) ⟨8700, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69600 / 8 = 43500 by norm_num, show 21 * 69600 / 4 = 365400 by norm_num]
        exact num_generic 43500 365400 481352741044415685849325945858795002240000000 443514963635859861737640000000 102030120000000 (by norm_num) (fun x => by ring))

theorem slice_231 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (231 * (2 ^ k) ^ 3) ((231 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 231 69696 10603 k hk (by norm_num) ⟨8712, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69696 / 8 = 43560 by norm_num, show 21 * 69696 / 4 = 365904 by norm_num]
        exact num_generic 43560 365904 482581869592668497240565027520735958900736000 444695040442902444126826752000 102311776512000 (by norm_num) (fun x => by ring))

theorem slice_232 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (232 * (2 ^ k) ^ 3) ((232 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 232 69800 10645 k hk (by norm_num) ⟨8725, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69800 / 8 = 43625 by norm_num, show 21 * 69800 / 4 = 366450 by norm_num]
        exact num_generic 43625 366450 483914716817405181258757978470430400560000000 445975016948633555690222500000 102617342500000 (by norm_num) (fun x => by ring))

theorem slice_233 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (233 * (2 ^ k) ^ 3) ((233 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 233 69896 10681 k hk (by norm_num) ⟨8737, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 69896 / 8 = 43685 by norm_num, show 21 * 69896 / 4 = 366954 by norm_num]
        exact num_generic 43685 366954 485146226866863643531981377826566989177536000 447157972610354121179643652000 102899807812000 (by norm_num) (fun x => by ring))

theorem slice_234 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (234 * (2 ^ k) ^ 3) ((234 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 234 70000 10720 k hk (by norm_num) ⟨8750, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70000 / 8 = 43750 by norm_num, show 21 * 70000 / 4 = 367500 by norm_num]
        exact num_generic 43750 367500 486481648705563115634575527143004850000000000 448441065501362387256250000000 103206250000000 (by norm_num) (fun x => by ring))

theorem slice_235 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (235 * (2 ^ k) ^ 3) ((235 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 235 70096 10750 k hk (by norm_num) ⟨8762, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70096 / 8 = 43810 by norm_num, show 21 * 70096 / 4 = 368004 by norm_num]
        exact num_generic 43810 368004 487715530380310382943316691541728667454336000 449626895631972827229025552000 103489524112000 (by norm_num) (fun x => by ring))

theorem slice_236 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (236 * (2 ^ k) ^ 3) ((236 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 236 70200 10791 k hk (by norm_num) ⟨8775, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70200 / 8 = 43875 by norm_num, show 21 * 70200 / 4 = 368550 by norm_num]
        exact num_generic 43875 368550 489053516118745330327366007204192589060000000 450913100150185506322222500000 103796842500000 (by norm_num) (fun x => by ring))

theorem slice_237 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (237 * (2 ^ k) ^ 3) ((237 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 237 70296 10826 k hk (by norm_num) ⟨8787, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70296 / 8 = 43935 by norm_num, show 21 * 70296 / 4 = 369054 by norm_num]
        exact num_generic 43935 369054 490289759514586286420344968643479992231136000 452101800351339637401472452000 104080925412000 (by norm_num) (fun x => by ring))

theorem slice_238 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (238 * (2 ^ k) ^ 3) ((238 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 238 70392 10859 k hk (by norm_num) ⟨8799, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70392 / 8 = 43995 by norm_num, show 21 * 70392 / 4 = 369558 by norm_num]
        exact num_generic 43995 369558 491527133010278702741797255251745990758432000 453291876620374723268434020000 104365396548000 (by norm_num) (fun x => by ring))

theorem slice_239 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (239 * (2 ^ k) ^ 3) ((239 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 239 70496 10900 k hk (by norm_num) ⟨8812, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70496 / 8 = 44060 by norm_num, show 21 * 70496 / 4 = 370104 by norm_num]
        exact num_generic 44060 370104 492868893592355861565478927129048212007936000 454582677585872971073484352000 104674011712000 (by norm_num) (fun x => by ring))

theorem slice_240 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (240 * (2 ^ k) ^ 3) ((240 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 240 70592 10938 k hk (by norm_num) ⟨8824, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70592 / 8 = 44120 by norm_num, show 21 * 70592 / 4 = 370608 by norm_num]
        exact num_generic 44120 370608 494108614099036912772361078283800755986432000 455775617392852817849585920000 104959291648000 (by norm_num) (fun x => by ring))

theorem slice_241 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (241 * (2 ^ k) ^ 3) ((241 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 241 70688 10972 k hk (by norm_num) ⟨8836, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70688 / 8 = 44180 by norm_num, show 21 * 70688 / 4 = 371112 by norm_num]
        exact num_generic 44180 371112 495349457629853224697559953814323025986560000 456969930125464403249645632000 105244959808000 (by norm_num) (fun x => by ring))

theorem slice_242 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (242 * (2 ^ k) ^ 3) ((242 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 242 70792 11012 k hk (by norm_num) ⟨8849, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70792 / 8 = 44245 by norm_num, show 21 * 70792 / 4 = 371658 by norm_num]
        exact num_generic 44245 371658 496694969420715011874864780645814476394432000 458265317042262990775122820000 105554871748000 (by norm_num) (fun x => by ring))

theorem slice_243 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (243 * (2 ^ k) ^ 3) ((243 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 243 70888 11047 k hk (by norm_num) ⟨8861, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70888 / 8 = 44305 by norm_num, show 21 * 70888 / 4 = 372162 by norm_num]
        exact num_generic 44305 372162 497938145190474181291982283245196709884160000 459462486752713199932684132000 105841348708000 (by norm_num) (fun x => by ring))

theorem slice_244 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (244 * (2 ^ k) ^ 3) ((244 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 244 70984 11083 k hk (by norm_num) ⟨8873, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 70984 / 8 = 44365 by norm_num, show 21 * 70984 / 4 = 372666 by norm_num]
        exact num_generic 44365 372666 499182436878920864639802323035036020046912000 460661026233342472212384196000 106128213892000 (by norm_num) (fun x => by ring))

theorem slice_245 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (245 * (2 ^ k) ^ 3) ((245 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 245 71080 11120 k hk (by norm_num) ⟨8885, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71080 / 8 = 44425 by norm_num, show 21 * 71080 / 4 = 373170 by norm_num]
        exact num_generic 44425 373170 500427842175200515188395587006159778953600000 461860934457925237878504100000 106415467300000 (by norm_num) (fun x => by ring))

theorem slice_246 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (246 * (2 ^ k) ^ 3) ((246 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 246 71176 11155 k hk (by norm_num) ⟨8897, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71176 / 8 = 44485 by norm_num, show 21 * 71176 / 4 = 373674 by norm_num]
        exact num_generic 44485 373674 501674358765331235727223636918962236453056000 463062210398847104591467012000 106703108932000 (by norm_num) (fun x => by ring))

theorem slice_247 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (247 * (2 ^ k) ^ 3) ((247 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 247 71272 11198 k hk (by norm_num) ⟨8909, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71272 / 8 = 44545 by norm_num, show 21 * 71272 / 4 = 374178 by norm_num]
        exact num_generic 44545 374178 502921984332203778565138909303404520172032000 464264853027104857407838180000 106991138788000 (by norm_num) (fun x => by ring))

theorem slice_248 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (248 * (2 ^ k) ^ 3) ((248 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 248 71368 11228 k hk (by norm_num) ⟨8921, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71368 / 8 = 44605 by norm_num, show 21 * 71368 / 4 = 374682 by norm_num]
        exact num_generic 44605 374682 504170716555581545530384715459014635515200000 465468861312306458780324932000 107279556868000 (by norm_num) (fun x => by ring))

theorem slice_249 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (249 * (2 ^ k) ^ 3) ((249 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 249 71464 11259 k hk (by norm_num) ⟨8933, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 71464 / 8 = 44665 by norm_num, show 21 * 71464 / 4 = 375186 by norm_num]
        exact num_generic 44665 375186 505420553112100587970595241454887465665152000 466674234222671048557776676000 107568363172000 (by norm_num) (fun x => by ring))

end Tetrahedral
