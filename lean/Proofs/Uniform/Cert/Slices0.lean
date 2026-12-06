import Proofs.Uniform.BroadSlice

namespace Tetrahedral
open Simplex Finset

theorem slice_50 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (50 * (2 ^ k) ^ 3) ((50 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 50 41848 0 k hk (by norm_num) ⟨5231, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 41848 / 8 = 26155 by norm_num, show 21 * 41848 / 4 = 219702 by norm_num]
        exact num_generic 26155 219702 182328024240199585635267112804516902871840000 164029369718113037788194532000 36885810628000 (by norm_num) (fun x => by ring))

theorem slice_51 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (51 * (2 ^ k) ^ 3) ((51 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 51 42120 107 k hk (by norm_num) ⟨5265, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 42120 / 8 = 26325 by norm_num, show 21 * 42120 / 4 = 221130 by norm_num]
        exact num_generic 26325 221130 184643722257909449832014400211418525937600000 166140980538231558403124100000 37366863300000 (by norm_num) (fun x => by ring))

theorem slice_52 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (52 * (2 ^ k) ^ 3) ((52 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 52 42400 204 k hk (by norm_num) ⟨5300, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 42400 / 8 = 26500 by norm_num, show 21 * 42400 / 4 = 222600 by norm_num]
        exact num_generic 26500 222600 187041511538369059891295101887985728640000000 168328237589367980376040000000 37865320000000 (by norm_num) (fun x => by ring))

theorem slice_53 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (53 * (2 ^ k) ^ 3) ((53 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 53 42664 311 k hk (by norm_num) ⟨5333, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 42664 / 8 = 26665 by norm_num, show 21 * 42664 / 4 = 223986 by norm_num]
        exact num_generic 26665 223986 189315246330116555762068735602970285178752000 170403076322386748114707876000 38338318372000 (by norm_num) (fun x => by ring))

theorem slice_54 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (54 * (2 ^ k) ^ 3) ((54 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 54 42936 412 k hk (by norm_num) ⟨5367, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 42936 / 8 = 26835 by norm_num, show 21 * 42936 / 4 = 225414 by norm_num]
        exact num_generic 26835 225414 191671009562401058504881428362304774772896000 172553533387756600920535332000 38828720772000 (by norm_num) (fun x => by ring))

theorem slice_55 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (55 * (2 ^ k) ^ 3) ((55 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 55 43200 513 k hk (by norm_num) ⟨5400, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 43200 / 8 = 27000 by norm_num, show 21 * 43200 / 4 = 226800 by norm_num]
        exact num_generic 27000 226800 193970197194092186830376054777273871360000000 174653098106784581100960000000 39307680000000 (by norm_num) (fun x => by ring))

theorem slice_56 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (56 * (2 ^ k) ^ 3) ((56 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 56 43456 620 k hk (by norm_num) ⟨5432, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 43456 / 8 = 27160 by norm_num, show 21 * 43456 / 4 = 228144 by norm_num]
        exact num_generic 27160 228144 196211643014368826051637910724041695256576000 176700651563451149394518272000 39774929152000 (by norm_num) (fun x => by ring))

theorem slice_57 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (57 * (2 ^ k) ^ 3) ((57 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 57 43712 720 k hk (by norm_num) ⟨5464, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 43712 / 8 = 27320 by norm_num, show 21 * 43712 / 4 = 229488 by norm_num]
        exact num_generic 27320 229488 198464808785502593171961919698737332805632000 178759626276586181299759360000 40244939008000 (by norm_num) (fun x => by ring))

theorem slice_58 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (58 * (2 ^ k) ^ 3) ((58 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 58 43968 822 k hk (by norm_num) ⟨5496, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 43968 / 8 = 27480 by norm_num, show 21 * 43968 / 4 = 230832 by norm_num]
        exact num_generic 27480 230832 200729667583494250571116823217644583936000000 180830010289532129378226432000 40717709568000 (by norm_num) (fun x => by ring))

theorem slice_59 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (59 * (2 ^ k) ^ 3) ((59 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 59 44224 927 k hk (by norm_num) ⟨5528, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 44224 / 8 = 27640 by norm_num, show 21 * 44224 / 4 = 232176 by norm_num]
        exact num_generic 27640 232176 203006192326201010399550659786503191519232000 182911791575401601927239936000 41193240832000 (by norm_num) (fun x => by ring))

theorem slice_60 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (60 * (2 ^ k) ^ 3) ((60 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 60 44472 1029 k hk (by norm_num) ⟨5559, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 44472 / 8 = 27795 by norm_num, show 21 * 44472 / 4 = 233478 by norm_num]
        exact num_generic 27795 233478 205222674765574522837095140333923889872032000 184939374371630037245132580000 41656544388000 (by norm_num) (fun x => by ring))

theorem slice_61 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (61 * (2 ^ k) ^ 3) ((61 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 61 44712 1115 k hk (by norm_num) ⟨5589, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 44712 / 8 = 27945 by norm_num, show 21 * 44712 / 4 = 234738 by norm_num]
        exact num_generic 27945 234738 207378034132304736404244017432625252085632000 186911714130964818698173860000 42107369508000 (by norm_num) (fun x => by ring))

theorem slice_62 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (62 * (2 ^ k) ^ 3) ((62 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 62 44960 1209 k hk (by norm_num) ⟨5620, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 44960 / 8 = 28100 by norm_num, show 21 * 44960 / 4 = 236040 by norm_num]
        exact num_generic 28100 236040 209615936675674215205967064532247878374400000 188960289345946670943054400000 42575771200000 (by norm_num) (fun x => by ring))

theorem slice_63 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (63 * (2 ^ k) ^ 3) ((63 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 63 45200 1303 k hk (by norm_num) ⟨5650, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 45200 / 8 = 28250 by norm_num, show 21 * 45200 / 4 = 237300 by norm_num]
        exact num_generic 28250 237300 211791978126292533173404662618280136560000000 190952923455278156024410000000 43031530000000 (by norm_num) (fun x => by ring))

theorem slice_64 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (64 * (2 ^ k) ^ 3) ((64 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 64 45440 1388 k hk (by norm_num) ⟨5680, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 45440 / 8 = 28400 by norm_num, show 21 * 45440 / 4 = 238560 by norm_num]
        exact num_generic 28400 238560 213978156355705852170548538505997108838400000 192955522965763063868646400000 43489715200000 (by norm_num) (fun x => by ring))

theorem slice_65 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (65 * (2 ^ k) ^ 3) ((65 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 65 45672 1474 k hk (by norm_num) ⟨5709, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 45672 / 8 = 28545 by norm_num, show 21 * 45672 / 4 = 239778 by norm_num]
        exact num_generic 28545 239778 216101075865739134659434229664684751852032000 194900832197416598293162980000 43934933988000 (by norm_num) (fun x => by ring))

theorem slice_66 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (66 * (2 ^ k) ^ 3) ((66 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 66 45904 1560 k hk (by norm_num) ⟨5738, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 45904 / 8 = 28690 by norm_num, show 21 * 45904 / 4 = 240996 by norm_num]
        exact num_generic 28690 240996 218233425130904159039391710203664204390272000 196855434668358029402649616000 44382420112000 (by norm_num) (fun x => by ring))

theorem slice_67 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (67 * (2 ^ k) ^ 3) ((67 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 67 46136 1657 k hk (by norm_num) ⟨5767, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 46136 / 8 = 28835 by norm_num, show 21 * 46136 / 4 = 242214 by norm_num]
        exact num_generic 28835 242214 220375183098483071454521246953279525921696000 198819321029302520281933732000 44832173572000 (by norm_num) (fun x => by ring))

theorem slice_68 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (68 * (2 ^ k) ^ 3) ((68 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 68 46360 1747 k hk (by norm_num) ⟨5795, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 46360 / 8 = 28975 by norm_num, show 21 * 46360 / 4 = 243390 by norm_num]
        exact num_generic 28975 243390 222451995136314999013131624120906749586400000 200724287565913762978168900000 45268569700000 (by norm_num) (fun x => by ring))

theorem slice_69 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (69 * (2 ^ k) ^ 3) ((69 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 69 46592 1837 k hk (by norm_num) ⟨5824, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 46592 / 8 = 29120 by norm_num, show 21 * 46592 / 4 = 244608 by norm_num]
        exact num_generic 29120 244608 224612184303995314421703129436058583826432000 202706394142795964850257920000 45722779648000 (by norm_num) (fun x => by ring))

theorem slice_70 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (70 * (2 ^ k) ^ 3) ((70 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 70 46816 1925 k hk (by norm_num) ⟨5852, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 46816 / 8 = 29260 by norm_num, show 21 * 46816 / 4 = 245784 by norm_num]
        exact num_generic 29260 245784 226706752227901887939619444502848227490816000 204628934957091406704534592000 46163478592000 (by norm_num) (fun x => by ring))

theorem slice_71 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (71 * (2 ^ k) ^ 3) ((71 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 71 47032 2009 k hk (by norm_num) ⟨5879, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 47032 / 8 = 29395 by norm_num, show 21 * 47032 / 4 = 246918 by norm_num]
        exact num_generic 29395 246918 228734747126876343893772342824326738409632000 206490977381464508895019300000 46590440068000 (by norm_num) (fun x => by ring))

theorem slice_72 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (72 * (2 ^ k) ^ 3) ((72 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 72 47256 2092 k hk (by norm_num) ⟨5907, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 47256 / 8 = 29535 by norm_num, show 21 * 47256 / 4 = 248094 by norm_num]
        exact num_generic 29535 248094 230846371999899784649300103136809318295776000 208430442115354164004242372000 47035290852000 (by norm_num) (fun x => by ring))

theorem slice_73 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (73 * (2 ^ k) ^ 3) ((73 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 73 47472 2175 k hk (by norm_num) ⟨5934, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 47472 / 8 = 29670 by norm_num, show 21 * 47472 / 4 = 249228 by norm_num]
        exact num_generic 29670 249228 232890778461332010129612680255585278972032000 210308787953193619726696080000 47466255888000 (by norm_num) (fun x => by ring))

theorem slice_74 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (74 * (2 ^ k) ^ 3) ((74 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 74 47688 2258 k hk (by norm_num) ⟨5961, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 47688 / 8 = 29805 by norm_num, show 21 * 47688 / 4 = 250362 by norm_num]
        exact num_generic 29805 250362 234943214861662396765424081958846689962560000 212195125451578524086568132000 47899186308000 (by norm_num) (fun x => by ring))

theorem slice_75 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (75 * (2 ^ k) ^ 3) ((75 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 75 47904 2342 k hk (by norm_num) ⟨5988, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 47904 / 8 = 29940 by norm_num, show 21 * 47904 / 4 = 251496 by norm_num]
        exact num_generic 29940 251496 237003663545465068279949202996129475126272000 214089446769924750121751616000 48334082112000 (by norm_num) (fun x => by ring))

theorem slice_76 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (76 * (2 ^ k) ^ 3) ((76 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 76 48112 2421 k hk (by norm_num) ⟨6014, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 48112 / 8 = 30070 by norm_num, show 21 * 48112 / 4 = 252588 by norm_num]
        exact num_generic 30070 252588 238995355412264250100997612962515742997632000 215921146437916621881078160000 48754728208000 (by norm_num) (fun x => by ring))

theorem slice_77 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (77 * (2 ^ k) ^ 3) ((77 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 77 48328 2510 k hk (by norm_num) ⟨6041, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 48328 / 8 = 30205 by norm_num, show 21 * 48328 / 4 = 253722 by norm_num]
        exact num_generic 30205 253722 241071480260243600690348937571840632566080000 217831116761263551342308932000 49193481988000 (by norm_num) (fun x => by ring))

theorem slice_78 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (78 * (2 ^ k) ^ 3) ((78 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 78 48536 2600 k hk (by norm_num) ⟨6067, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 48536 / 8 = 30335 by norm_num, show 21 * 48536 / 4 = 254814 by norm_num]
        exact num_generic 30335 254814 243078234570054877656318846801390946883296000 219677871132137300332302532000 49617843172000 (by norm_num) (fun x => by ring))

theorem slice_79 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (79 * (2 ^ k) ^ 3) ((79 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 79 48744 2678 k hk (by norm_num) ⟨6093, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 48744 / 8 = 30465 by norm_num, show 21 * 48744 / 4 = 255906 by norm_num]
        exact num_generic 30465 255906 245092353658819707789004533038121191496192000 221532000018030495228841956000 50044026852000 (by norm_num) (fun x => by ring))

theorem slice_80 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (80 * (2 ^ k) ^ 3) ((80 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 80 48944 2750 k hk (by norm_num) ⟨6118, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 48944 / 8 = 30590 by norm_num, show 21 * 48944 / 4 = 256956 by norm_num]
        exact num_generic 30590 256956 247035936960632336319835517603597200177792000 223321764108399727189424656000 50455537552000 (by norm_num) (fun x => by ring))

theorem slice_81 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (81 * (2 ^ k) ^ 3) ((81 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 81 49152 2824 k hk (by norm_num) ⟨6144, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 49152 / 8 = 30720 by norm_num, show 21 * 49152 / 4 = 258048 by norm_num]
        exact num_generic 30720 258048 249064455470082659670583775023008350994432000 225190337571794185554493440000 50885296128000 (by norm_num) (fun x => by ring))

theorem slice_82 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (82 * (2 ^ k) ^ 3) ((82 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 82 49352 2896 k hk (by norm_num) ⟨6169, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 49352 / 8 = 30845 by norm_num, show 21 * 49352 / 4 = 259098 by norm_num]
        exact num_generic 30845 259098 251021854368511800143030811279902484826432000 226993977356228013173238340000 51300244228000 (by norm_num) (fun x => by ring))

theorem slice_83 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (83 * (2 ^ k) ^ 3) ((83 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 83 49552 2976 k hk (by norm_num) ⟨6194, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 49552 / 8 = 30970 by norm_num, show 21 * 49552 / 4 = 260148 by norm_num]
        exact num_generic 30970 260148 252986003597168362750015437759732811138432000 228804409172164823324068240000 51716877328000 (by norm_num) (fun x => by ring))

theorem slice_84 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (84 * (2 ^ k) ^ 3) ((84 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 84 49744 3039 k hk (by norm_num) ⟨6218, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 49744 / 8 = 31090 by norm_num, show 21 * 49744 / 4 = 261156 by norm_num]
        exact num_generic 31090 261156 254877924046116628336565665302875877304192000 230548807654065382235005456000 52118430352000 (by norm_num) (fun x => by ring))

theorem slice_85 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (85 * (2 ^ k) ^ 3) ((85 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 85 49944 3117 k hk (by norm_num) ⟨6243, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 49944 / 8 = 31215 by norm_num, show 21 * 49944 / 4 = 262206 by norm_num]
        exact num_generic 31215 262206 256855261611748604720399640763726724685792000 232372533062213517154713156000 52538366052000 (by norm_num) (fun x => by ring))

theorem slice_86 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (86 * (2 ^ k) ^ 3) ((86 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 86 50136 3183 k hk (by norm_num) ⟨6267, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 50136 / 8 = 31335 by norm_num, show 21 * 50136 / 4 = 263214 by norm_num]
        exact num_generic 31335 263214 258759815844016823750121666768295576857696000 234129681393268140915081732000 52943089572000 (by norm_num) (fun x => by ring))

theorem slice_87 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (87 * (2 ^ k) ^ 3) ((87 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 87 50336 3264 k hk (by norm_num) ⟨6292, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 50336 / 8 = 31460 by norm_num, show 21 * 50336 / 4 = 264264 by norm_num]
        exact num_generic 31460 264264 260750285342938546788051567621214571754496000 235966675345359400059821632000 53366327872000 (by norm_num) (fun x => by ring))

theorem slice_88 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (88 * (2 ^ k) ^ 3) ((88 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 88 50528 3337 k hk (by norm_num) ⟨6316, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 50528 / 8 = 31580 by norm_num, show 21 * 50528 / 4 = 265272 by norm_num]
        exact num_generic 31580 265272 262667418998066223792324921277910766791680000 237736549384674140151418432000 53774221888000 (by norm_num) (fun x => by ring))

theorem slice_89 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (89 * (2 ^ k) ^ 3) ((89 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 89 50712 3407 k hk (by norm_num) ⟨6339, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 50712 / 8 = 31695 by norm_num, show 21 * 50712 / 4 = 266238 by norm_num]
        exact num_generic 31695 266238 264510435138062469263342912905747977265632000 239438519278040345150785860000 54166577508000 (by norm_num) (fun x => by ring))

theorem slice_90 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (90 * (2 ^ k) ^ 3) ((90 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 90 50904 3485 k hk (by norm_num) ⟨6363, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 50904 / 8 = 31815 by norm_num, show 21 * 50904 / 4 = 267246 by norm_num]
        exact num_generic 31815 267246 266439583297984839514980239260489263730272000 241220576750687900798842116000 54577512612000 (by norm_num) (fun x => by ring))

theorem slice_91 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (91 * (2 ^ k) ^ 3) ((91 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 91 51096 3562 k hk (by norm_num) ⟨6387, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 51096 / 8 = 31935 by norm_num, show 21 * 51096 / 4 = 268254 by norm_num]
        exact num_generic 31935 268254 268374846961846847552140272686205173658336000 243008846863571317702970052000 54990000612000 (by norm_num) (fun x => by ring))

theorem slice_92 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (92 * (2 ^ k) ^ 3) ((92 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 92 51280 3628 k hk (by norm_num) ⟨6410, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 51280 / 8 = 32050 by norm_num, show 21 * 51280 / 4 = 269220 by norm_num]
        exact num_generic 32050 269220 270235200934862797510418147380110106441600000 244728430003305892228099600000 55386758800000 (by norm_num) (fun x => by ring))

theorem slice_93 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (93 * (2 ^ k) ^ 3) ((93 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 93 51464 3701 k hk (by norm_num) ⟨6433, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 51464 / 8 = 32165 by norm_num, show 21 * 51464 / 4 = 270186 by norm_num]
        exact num_generic 32165 270186 272101147456019458473214088088468320105152000 246453708214190804421756676000 55784943172000 (by norm_num) (fun x => by ring))

theorem slice_94 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (94 * (2 ^ k) ^ 3) ((94 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 94 51648 3773 k hk (by norm_num) ⟨6456, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 51648 / 8 = 32280 by norm_num, show 21 * 51648 / 4 = 271152 by norm_num]
        exact num_generic 32280 271152 273972674741868972051920621148095296266240000 248184676263324005542732032000 56184553728000 (by norm_num) (fun x => by ring))

theorem slice_95 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (95 * (2 ^ k) ^ 3) ((95 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 95 51832 3842 k hk (by norm_num) ⟨6479, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 51832 / 8 = 32395 by norm_num, show 21 * 51832 / 4 = 272118 by norm_num]
        exact num_generic 32395 272118 275849770966758576026712187748736910265632000 249921328899060704455612900000 56585590468000 (by norm_num) (fun x => by ring))

theorem slice_96 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (96 * (2 ^ k) ^ 3) ((96 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 96 52008 3915 k hk (by norm_num) ⟨6501, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 52008 / 8 = 32505 by norm_num, show 21 * 52008 / 4 = 273042 by norm_num]
        exact num_generic 32505 273042 277650454379598289217879487127145004923520000 251587789264123760079588132000 56970525348000 (by norm_num) (fun x => by ring))

theorem slice_97 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (97 * (2 ^ k) ^ 3) ((97 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 97 52192 3983 k hk (by norm_num) ⟨6524, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 52192 / 8 = 32620 by norm_num, show 21 * 52192 / 4 = 274008 by norm_num]
        exact num_generic 32620 274008 279538411991058047097192421134337977490432000 253335548656568389490221120000 57374352448000 (by norm_num) (fun x => by ring))

theorem slice_98 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (98 * (2 ^ k) ^ 3) ((98 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 98 52368 4056 k hk (by norm_num) ⟨6546, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 52368 / 8 = 32730 by norm_num, show 21 * 52368 / 4 = 274932 by norm_num]
        exact num_generic 32730 274932 281349462715828778655974527152334886563200000 255012623176769878662252432000 57761956368000 (by norm_num) (fun x => by ring))

theorem slice_99 (k : ℕ) (hk : 19 ≤ k) : 99 * (2 ^ k) ^ 3 ≤
    100 * ((Icc (99 * (2 ^ k) ^ 3) ((99 + 1) * (2 ^ k) ^ 3 - 1)).filter (fun n => SumOfAtMost 3 7 n)).card :=
  slice99 99 52552 4130 k hk (by norm_num) ⟨6569, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
    (by rw [show 5 * 52552 / 8 = 32845 by norm_num, show 21 * 52552 / 4 = 275898 by norm_num]
        exact num_generic 32845 275898 283248235967874252373966326195809583418432000 256771469010624355656716740000 58168573828000 (by norm_num) (fun x => by ring))

end Tetrahedral
