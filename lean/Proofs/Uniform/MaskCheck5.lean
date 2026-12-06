import Proofs.Uniform.MaskCheck4
import Proofs.Uniform.BoxSound5
import Proofs.Uniform.StripCount5

/-!
# Checker with rule 445_five on the class `n ≡ 1 (mod 4)` (residues mod 4096 and mod 5)

Certificate: base witness lists `L` (as `MaskCheck4`) and (4,4,5) witnesses `L5 = (j, dd)` per θ-bin.  The count
runs over rows `a ≡ 1 (mod 4)` (`t ≡ 1 ⇔ n ≡ 1 mod 4`), `t mod 5`, `S mod 5`, for each `D mod 5 ∈ {1,2,3,4}`.
-/

namespace Tetrahedral

open Simplex Finset

def Po5 (dd c : ℕ) : Bool := c % 2 ^ dd == 0 && (c / 2 ^ dd) % 4 == 1

def RmO5 : ℕ → ℕ
  | 0 => 139251850855087000892233694762216584343995233206317837384564464437860521062874327579843574924666341112118680895258568378398343125091439147635098145046848703726127596872494666445381545351251162441923742668247459496850175845253028366089644624579278215666241054494107160542837873165349147881929063704479737200891591863584238371459587417358701458746610593791043129240403559525741203335462986649028562072225844741318038864842431721924599564545041583018599530013358538846534455608223345822444513406804396278435940102664482182588257735361839576778291745577820900162842465712849083406696799773388312637981679423265625948936507534121766081443430911384011681149613711236026359760308422535690400890026064677322884855916038050016637868654287884727997705401786614873572569480910817878744569717903972207313304393909804602275363102541519320798359066949728452758371050526458748800988392756655976406742885650287308842850750806120388818256894445714192097393053329586904195435129763180035633741319972799478773262560236616642362459982327421233357110542729749257755406774342429579542899516439584655042602708994266992123548921449886451343788257307269730914311863686413750144787066840321795625296889762198868150880389437565071124812032507294445387087225378
  | 1 => 16382570688833764810851022913201951099293556847802098515831113463277708360338156185863949991137216601425727164148066868046863897069581076192364487652570435732485599632058196052397828864853077934343969725676171705511785393559179807775252308774032731254851888764012607122686808607688135044932831024056439670693128454539322161348186754983376642205483599269534485792988654061851906274760351370473948479085393498978592807628521379049952889946475480355129356472159828099592288895085099508522883930212281915110110600313468492069206792395510538444504911244449517666216760672099892165493741149810389722115491696854779523404295004014325421346285989574589609547013377792473689383565696768904753045885419373802692335990122123531369161018151515850352671223739601749832066997754213868087596437400467318507447575754094659091219188534296390682159890229379817971573064767818676329528046206665408989028574782386742216805970683072986919794928758319316717340359215245518140639427030962357133381331761505821032148536498425487336759997920873086277307122674088147971224326393227009357988178404657018240306201058149057896888108405868994275739794977325850695801395727813382369974949040037858308858457619082219782456516404419420132330827353799346516127908868
  | 2 => 254981644962393226628031485030380561856709055996919821258071804875917639849621107951189883130540336208960734072343453199172978942717215193655478407043897832412227231627364919103468153538569306371112369271224462342595881611816028136579802471191170914472402937961285713971779122298648016263546008156520461800671259992829916908142984513359947738606748626763182658256632748044387646299772005766131493837904957182546191558420566210894208403836194246772441345870191877036455858289262249159889244049996605682647635802544256685902051243509891648941710680847463309980027403456807660163326710502885443145766407733148319430417042864036193328346863650966375245867912494824493219977676214302019502659695243172026339859768437720332593945807805694168913170797503529180265634206291266429378932877828285112956382502009255394415862856564924368593928252597351252475845366036088347541292547963663953136631514122750851623439232421369446222489163553608042293235162883198725924349058847663146044845630529273479099588116707011476058521368418258152175986345121994520952907803785634386894757640539408844207100405574304403064406356511579677443420933499235030284846626113826962956808545370239039826590780063536494668583912909251675211374744806215509978644496
  | 3 => 62250428298492326869531772288723758940863098645814076630440039641953129340585283537834171995798486036031123566191544489170509225070959047537843577104572460115593263439550768354601072014543065778686816734662730937966860030044958575846877939775374744519255489378222552505431526569393903599748785121447844558199797974964961327651368726273084880566824511775194508935503974376462186868430842001588475233936239298728032484470284867697748362930544699152525467047973969400236411990603719830908157297403690906241698168068543066884856186523006338145892715466979156196964134081647352832952795642860782311248035822975923690231055523209470882914228884682881485784924545175883722471929130549648474030778398320832833937413903650233021089352959261282979244285824137004810262100808097149244898699135641878744863512705007649276802504005962889627276989205450662062858016945807918590424962500856359769078600271053200878511798201655723325141929243903881421056237028414172372699161413592479617888064581356724683665866110932505560772417026902824889997734439353530604796143561196731469492382144903512631240467052029700001991267592127726919064573233253894510849535648888893408440067838378696571790782016518667541958628050536747232586110394120087273728
  | 4 => 3710414664983661150004824752898062005630436178226481992557218334587007476157235239988265743231434999497731363737793645237073469064452696383287026396832317903814734317527679349586878690434653812299755232356000665520205046555796719356673777388833034133561041938900931622481331969444525277263290182181484537366233706526643688173989464005436810064052758959680105403021190324181953797614281474331479562808805540591844072433316347584432743798426049571628791744041383364801094426026907249047789028633282483407434133723870127321838647226814873362549967550904652205183675074884213332634349901214710057355646768893625050737877647207059641093710193733011248202046713643469735819228021800863088004061994600591997356942380307595541954803936094065314762404155036590312698508495039856459864929904895692843429131062946474913487901471564219862459853611452392273731357432993936754333519760026994240669796110298443426052242730178782353423897068252669781338825565282069743175272731740121275754464617248824076207735959484937010349892486943218550853478132193215587789797495090534389275013338732599721957221590765375087443829843807236349087509885110307277568423619621231475132383846559692750642715824205908707002061436403390452065191652818944
  | _ => 0

lemma tabO5_ok : ((List.range 5).all fun dd => Nat.blt (RmO5 dd) (2 ^ 4096) &&
    (List.range 4096).all fun c => (RmO5 dd).testBit c == Po5 dd c) = true := by
  decide +kernel

lemma tabO5_lt (dd : ℕ) (hd : dd < 5) : RmO5 dd < 2 ^ 4096 := by
  have := tabO5_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at this
  exact (this dd hd).1

lemma tabO5_bit (dd c : ℕ) (hd : dd < 5) (hc : c < 4096) : (RmO5 dd).testBit c = Po5 dd c := by
  have := tabO5_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
  exact (this dd hd).2 c hc

def wMaskO5 (r : ℕ) (w : ℕ × ℕ) : ℕ := rot4 (RmO5 w.2) (shK4 w.1 w.2 6 r)

lemma wMaskO5_bit (a b : ℕ) (w : ℕ × ℕ) (hd : w.2 < 5) (hb : b < 4096) :
    (wMaskO5 (a ^ 2 % 1024) w).testBit b = resO5 w.1 w.2 a b := by
  unfold wMaskO5
  rw [rot4_bit _ _ _ (tabO5_lt _ hd) (by unfold shK4; exact Nat.mod_lt _ (by norm_num)) hb,
    tabO5_bit _ _ hd (Nat.mod_lt _ (by norm_num)), resO5, ← resC4_row]
  rfl

def uMask5 (ws : List (ℕ × ℕ)) (r t5 s5 d5 : ℕ) : ℕ :=
  ws.foldl (fun acc w => acc ||| (if Z5 w.1 w.2 t5 s5 d5 = 0 then wMaskO5 r w else 0)) 0

lemma uMask5_bit (ws : List (ℕ × ℕ)) (r t5 s5 d5 b : ℕ) :
    (uMask5 ws r t5 s5 d5).testBit b = ws.any (fun w => Z5 w.1 w.2 t5 s5 d5 == 0 && (wMaskO5 r w).testBit b) := by
  unfold uMask5
  have : ∀ (init : ℕ), (ws.foldl (fun acc w => acc ||| (if Z5 w.1 w.2 t5 s5 d5 = 0 then wMaskO5 r w else 0)) init).testBit b
      = (init.testBit b || ws.any (fun w => Z5 w.1 w.2 t5 s5 d5 == 0 && (wMaskO5 r w).testBit b)) := by
    induction ws with
    | nil => intro init; simp
    | cons w ws ih =>
      intro init
      simp only [List.foldl, ih, Nat.testBit_lor, List.any_cons, Bool.or_assoc]
      congr 2
      by_cases h : Z5 w.1 w.2 t5 s5 d5 = 0 <;> simp [h]
  rw [this]; simp

def rowL4o : List (ℕ × ℕ) := [(1,8),(9,8),(17,8),(25,8),(33,8),(41,8),(49,8),(57,8),(65,8),(73,8),(81,8),(89,8),(97,8),(105,8),(113,8),(121,8),(129,8),(137,8),(145,8),(153,8),(161,8),(169,8),(177,8),(185,8),(193,8),(201,8),(209,8),(217,8),(225,8),(233,8),(241,8),(249,8),(257,8),(265,8),(273,8),(281,8),(289,8),(297,8),(305,8),(313,8),(321,8),(329,8),(337,8),(345,8),(353,8),(361,8),(369,8),(377,8),(385,8),(393,8),(401,8),(409,8),(417,8),(425,8),(433,8),(441,8),(449,8),(457,8),(465,8),(473,8),(481,8),(489,8),(497,8),(505,8),(513,8),(521,8),(529,8),(537,8),(545,8),(553,8),(561,8),(569,8),(577,8),(585,8),(593,8),(601,8),(609,8),(617,8),(625,8),(633,8),(641,8),(649,8),(657,8),(665,8),(673,8),(681,8),(689,8),(697,8),(705,8),(713,8),(721,8),(729,8),(737,8),(745,8),(753,8),(761,8),(769,8),(777,8),(785,8),(793,8),(801,8),(809,8),(817,8),(825,8),(833,8),(841,8),(849,8),(857,8),(865,8),(873,8),(881,8),(889,8),(897,8),(905,8),(913,8),(921,8),(929,8),(937,8),(945,8),(953,8),(961,8),(969,8),(977,8),(985,8),(993,8),(1001,8),(1009,8),(1017,8)]

def cellCount5 (ws : List (ℕ × ℕ × ℕ)) (w5 : List (ℕ × ℕ)) (d5 : ℕ) : ℕ :=
  (rowL4o.map fun x => x.2 * ((List.range 5).map fun t5 => ((List.range 5).map fun s5 =>
    pcS4 (uMask4 ws x.1 ||| uMask5 w5 x.1 t5 s5 d5)).sum).sum).sum

def chunkCount5 (L : List (List (ℕ × ℕ × ℕ))) (L5 : List (List (ℕ × ℕ))) (d5 : ℕ) : ℕ :=
  ((List.range 16).map fun τ => cellCount5 (L.getD τ []) (L5.getD τ []) d5).sum

def w5OK (q0 q1 τ : ℕ) (w : ℕ × ℕ) : Bool :=
  Nat.ble w.2 4 && Nat.blt w.1 64 && WL q0 τ w.1 w.2 6 && WU (q1 - 1) τ w.1 w.2 6

def chunkOK5 (q0 q1 : ℕ) (L5 : List (List (ℕ × ℕ))) : Bool :=
  (List.range 16).all fun τ => (L5.getD τ []).all (w5OK q0 q1 τ)

def good5 (L : List (List (ℕ × ℕ × ℕ))) (L5 : List (List (ℕ × ℕ))) (d5 τ a b t5 s5 : ℕ) : Bool :=
  a % 4 == 1 && ((L.getD τ []).any (fun w => (wMask4 (a ^ 2 % 1024) w).testBit b) ||
    (L5.getD τ []).any (fun w => Z5 w.1 w.2 t5 s5 d5 == 0 && (wMaskO5 (a ^ 2 % 1024) w).testBit b))

set_option linter.constructorNameAsVariable false in
lemma crt_sum (F : ℕ → ℕ → ℕ) : ∑ y ∈ range 20480, F (y % 4096) (y % 5) = ∑ a ∈ range 4096, ∑ t5 ∈ range 5, F a t5 := by
  rw [← Finset.sum_product' (f := fun a t5 => F a t5)]
  refine Finset.sum_nbij' (fun y => (y % 4096, y % 5)) (fun p => (16385 * p.1 + 4096 * p.2) % 20480) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  · intro y hy; simp only [Finset.mem_range] at hy ⊢; omega
  · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp; ext <;> simp <;> omega
  · intro y _; rfl

lemma rowL4o_cnt' : ∀ r < 1024, 8 * ((range 512).filter (fun a => a % 4 = 1 ∧ a ^ 2 % 1024 = r)).card
    = (rowL4o.map fun x => if x.1 = r then x.2 else 0).sum := by
  decide +kernel

lemma rowL4o_lt : ∀ x ∈ rowL4o, x.1 < 1024 := by
  have : (rowL4o.all fun x => Nat.blt x.1 1024) = true := by decide +kernel
  simpa [List.all_eq_true] using this

lemma rows_sum4o (f : ℕ → ℕ) :
    ∑ a ∈ range 4096, (if a % 4 = 1 then f (a ^ 2 % 1024) else 0) = (rowL4o.map fun x => x.2 * f x.1).sum := by
  have hsplit : ∀ a, (if a % 4 = 1 then f (a ^ 2 % 1024) else 0)
      = ∑ r ∈ range 1024, (if a % 4 = 1 ∧ a ^ 2 % 1024 = r then 1 else 0) * f r := by
    intro a
    by_cases h : a % 4 = 1
    · rw [if_pos h]
      have : ∀ r ∈ range 1024, (if a % 4 = 1 ∧ a ^ 2 % 1024 = r then 1 else 0) * f r
          = if a ^ 2 % 1024 = r then f r else 0 := by
        intro r _; by_cases hr : a ^ 2 % 1024 = r <;> simp [h, hr]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
    · rw [if_neg h]; symm; apply Finset.sum_eq_zero; intro r _; simp [h]
  rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_comm, ← sum_list_ite 1024 rowL4o rowL4o_lt f]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_mul]
  refine congrArg (· * f r) ?_
  rw [← rowL4o_cnt' r (Finset.mem_range.mp hr), Finset.card_filter]
  have hp : ∀ x, (fun a => if a % 4 = 1 ∧ a ^ 2 % 1024 = r then 1 else 0) (x + 512)
      = (fun a => if a % 4 = 1 ∧ a ^ 2 % 1024 = r then 1 else 0) x := by
    intro x; simp only [show (x + 512) ^ 2 = x ^ 2 + 1024 * (x + 256) by ring, Nat.add_mul_mod_self_left,
      show (x + 512) % 4 = x % 4 by omega]
  have := sum_block_periodic 512 (fun a => if a % 4 = 1 ∧ a ^ 2 % 1024 = r then 1 else 0) hp 0 8
  simp only [zero_add] at this
  rw [show (4096 : ℕ) = 512 * 8 by norm_num, this]

lemma tet_two_mod4 (t : ℕ) : tet (2 * t) % 4 = t % 4 := by
  have h := tet_two_mul t
  have h' : 3 * tet (2 * t) + t = 4 * t ^ 3 := by
    have : (3 * tet (2 * t) + t : ℤ) = 4 * (t : ℤ) ^ 3 := by linarith
    exact_mod_cast this
  omega

lemma count_b (ws : List (ℕ × ℕ × ℕ)) (w5 : List (ℕ × ℕ)) (r t5 s5 d5 : ℕ) :
    ((range 4096).filter (fun b => ((ws.any fun w => (wMask4 r w).testBit b) ||
      w5.any (fun w => Z5 w.1 w.2 t5 s5 d5 == 0 && (wMaskO5 r w).testBit b)) = true)).card
      = pcS4 (uMask4 ws r ||| uMask5 w5 r t5 s5 d5) := by
  rw [pcS4_eq]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro b _
  rw [Nat.testBit_lor, uMask5_bit]
  simp only [uMask4, foldl_lor_bit, Nat.zero_testBit, Bool.false_or]

lemma cell5_eq (ws : List (ℕ × ℕ × ℕ)) (w5 : List (ℕ × ℕ)) (d5 : ℕ) :
    ∑ y ∈ range 20480, ((range 20480).filter (fun x =>
      (y % 4096 % 4 == 1 && ((ws.any fun w => (wMask4 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096)) ||
        w5.any (fun w => Z5 w.1 w.2 (y % 5) (x % 5) d5 == 0 && (wMaskO5 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096))))
        = true)).card = cellCount5 ws w5 d5 := by
  let P : ℕ → ℕ → ℕ → ℕ → Bool := fun r b t5 s5 => (ws.any fun w => (wMask4 r w).testBit b) ||
    w5.any (fun w => Z5 w.1 w.2 t5 s5 d5 == 0 && (wMaskO5 r w).testBit b)
  have h1 : ∀ a t5, ((range 20480).filter (fun x => (a % 4 == 1 && P (a ^ 2 % 1024) (x % 4096) t5 (x % 5)) = true)).card
      = if a % 4 = 1 then ∑ s5 ∈ range 5, ((range 4096).filter (fun b => P (a ^ 2 % 1024) b t5 s5 = true)).card else 0 := by
    intro a t5
    rw [Finset.card_filter]
    rw [crt_sum (fun b s5 => if (a % 4 == 1 && P (a ^ 2 % 1024) b t5 s5) = true then 1 else 0)]
    rw [Finset.sum_comm]
    by_cases ha : a % 4 = 1
    · rw [if_pos ha]; apply Finset.sum_congr rfl; intro s5 _
      rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro b _; simp [ha]
    · rw [if_neg ha]; apply Finset.sum_eq_zero; intro s5 _; apply Finset.sum_eq_zero; intro b _; simp [ha]
  have h0 : ∀ y ∈ range 20480, ((range 20480).filter (fun x =>
      (y % 4096 % 4 == 1 && ((ws.any fun w => (wMask4 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096)) ||
        w5.any (fun w => Z5 w.1 w.2 (y % 5) (x % 5) d5 == 0 && (wMaskO5 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096))))
        = true)).card
      = (fun a t5 => ((range 20480).filter (fun x => (a % 4 == 1 && P (a ^ 2 % 1024) (x % 4096) t5 (x % 5)) = true)).card)
          (y % 4096) (y % 5) := fun y _ => rfl
  refine (Finset.sum_congr rfl h0).trans ?_
  refine (crt_sum (fun a t5 => ((range 20480).filter (fun x => (a % 4 == 1 && P (a ^ 2 % 1024) (x % 4096) t5 (x % 5)) = true)).card)).trans ?_
  simp only [h1]
  have h2 : ∀ a ∈ range 4096, ∑ t5 ∈ range 5, (if a % 4 = 1 then ∑ s5 ∈ range 5,
      ((range 4096).filter (fun b => P (a ^ 2 % 1024) b t5 s5 = true)).card else 0)
      = if a % 4 = 1 then (fun r => ∑ t5 ∈ range 5, ∑ s5 ∈ range 5, pcS4 (uMask4 ws r ||| uMask5 w5 r t5 s5 d5))
          (a ^ 2 % 1024) else 0 := by
    intro a _
    by_cases ha : a % 4 = 1
    · simp only [if_pos ha]; apply Finset.sum_congr rfl; intro t5 _; apply Finset.sum_congr rfl; intro s5 _
      exact count_b ws w5 _ t5 s5 d5
    · simp [ha]
  refine (Finset.sum_congr rfl h2).trans ?_
  refine (rows_sum4o (fun r => ∑ t5 ∈ range 5, ∑ s5 ∈ range 5, pcS4 (uMask4 ws r ||| uMask5 w5 r t5 s5 d5))).trans ?_
  rw [cellCount5]
  refine congrArg List.sum (List.map_congr_left (fun x _ => ?_))
  simp only [list_range_sum]

lemma pow_two_mod5 (l : ℕ) : 2 ^ l % 5 = 1 ∨ 2 ^ l % 5 = 2 ∨ 2 ^ l % 5 = 3 ∨ 2 ^ l % 5 = 4 := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ]; omega

/-- **Chunk bound with rule 445_five, class `n ≡ 1 (mod 4)`.** -/
theorem chunk_bound5 (l q0 q1 C : ℕ) (hl : 16 ≤ l) (hq : q0 < q1) (L : List (List (ℕ × ℕ × ℕ)))
    (L5 : List (List (ℕ × ℕ))) (hok : chunkOK q0 q1 L = true) (hok5 : chunkOK5 q0 q1 L5 = true)
    (hCd0 : C ≤ chunkCount5 L L5 (2 ^ l % 5)) :
    ((q1 - q0) * 16 * (2 ^ l) ^ 2 / 20480) * ((2 ^ l / 16) / 20480) * C ≤
      ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  set d5 := 2 ^ l % 5 with hd5
  have hCd : C ≤ chunkCount5 L L5 d5 := hCd0
  simp only [chunkOK, List.all_eq_true, List.mem_range] at hok
  simp only [chunkOK5, List.all_eq_true, List.mem_range] at hok5
  have hwok : ∀ τ < 16, ∀ w ∈ L.getD τ [], w.1 < 9 ∧ w.2.1 ≤ 4 ∧ w.2.2 < 64 ∧ WL q0 τ w.2.2 w.2.1 w.1 = true ∧
      WU (q1 - 1) τ w.2.2 w.2.1 w.1 = true := by
    intro τ hτ w hw
    have := hok τ hτ w hw
    simp only [wOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hwok5 : ∀ τ < 16, ∀ w ∈ L5.getD τ [], w.2 ≤ 4 ∧ w.1 < 64 ∧ WL q0 τ w.1 w.2 6 = true ∧
      WU (q1 - 1) τ w.1 w.2 6 = true := by
    intro τ hτ w hw
    have := hok5 τ hτ w hw
    simp only [w5OK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hcnt : chunkCount5 L L5 d5 = ∑ τ ∈ range 16, ∑ y ∈ range 20480,
      ((range 20480).filter (fun x => good5 L L5 d5 τ (y % 4096) (x % 4096) (y % 5) (x % 5) = true)).card := by
    rw [chunkCount5, list_range_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [← cell5_eq]; rfl
  refine le_trans (Nat.mul_le_mul_left _ (hCd.trans hcnt.le))
    (strip_count5 (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n) l q0 q1 hl hq.le (good5 L L5 d5) ?_)
  intro t S ht hn1 hn2 hg
  set D := 2 ^ l with hD
  have hD0 : 0 < D := by positivity
  set τ := 16 * t / D with hτdef
  have hτ : τ < 16 := by rw [hτdef, Nat.div_lt_iff_lt_mul hD0]; omega
  simp only [good5, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hg
  obtain ⟨ht4, hg⟩ := hg
  set n := tet (2 * t) + D * S with hn
  have hn4 : n % 4 = 1 := by
    have h4D : 4 ∣ D := by
      rw [hD, show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
    have hDS : (D * S) % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4D S)
    have := tet_two_mod4 t
    rw [hn]; omega
  refine ⟨hn4, ?_⟩
  have hK0 : 0 < 16 * D ^ 3 := by positivity
  set q := n / (16 * D ^ 3) - 200 with hqdef
  have hqa : (200 + q0) * (16 * D ^ 3) ≤ n := by rw [← mul_assoc]; exact hn1
  have hqb : n < (200 + q1) * (16 * D ^ 3) := by rw [← mul_assoc]; exact hn2
  have hlo : 200 + q0 ≤ n / (16 * D ^ 3) := (Nat.le_div_iff_mul_le hK0).mpr hqa
  have hhi : n / (16 * D ^ 3) < 200 + q1 := (Nat.div_lt_iff_lt_mul hK0).mpr hqb
  have hq200 : 200 + q = n / (16 * D ^ 3) := by omega
  have hn1' : (200 + q) * 16 * D ^ 3 ≤ n := by
    rw [mul_assoc, hq200]; exact Nat.div_mul_le_self n _
  have hn2' : n < (201 + q) * 16 * D ^ 3 := by
    rw [mul_assoc, show 201 + q = n / (16 * D ^ 3) + 1 by omega]
    have h1 := Nat.div_add_mod n (16 * D ^ 3)
    have h2 := Nat.mod_lt n hK0
    rw [Nat.add_mul, one_mul]; linarith [mul_comm (16 * D ^ 3) (n / (16 * D ^ 3))]
  have ht1 : τ * 2 ^ l ≤ 16 * t := Nat.div_mul_le_self _ _
  have ht2 : 16 * t < (τ + 1) * D := by
    have h1 := Nat.div_add_mod (16 * t) D
    have h2 := Nat.mod_lt (16 * t) hD0
    rw [← hτdef] at h1
    rw [Nat.add_mul, one_mul]; linarith [mul_comm D τ]
  rcases hg with ⟨w, hw, hbit⟩ | ⟨w, hw, hz, hbit⟩
  · obtain ⟨hr9, hdd, hj, hWL, hWU⟩ := hwok τ hτ w hw
    have hR : resOK4 w.2.2 w.2.1 w.1 (t % 4096) (S % 4096) = true := by
      rw [wMask4_bit _ _ _ hr9 (by omega) (Nat.mod_lt _ (by norm_num)), ← resC4_row] at hbit
      exact hbit
    exact box_sound4 l q τ w.2.2 w.2.1 w.1 (t % 4096) (S % 4096) t S (by omega) hdd hj hτ
      (WL_mono q0 q τ _ _ _ (by omega) hWL) (WU_mono (q1 - 1) q τ _ _ _ (by omega) hWU) hR ht1 ht2 rfl rfl hn1' hn2'
  · obtain ⟨hdd, hj, hWL, hWU⟩ := hwok5 τ hτ w hw
    have hR : resO5 w.1 w.2 (t % 4096) (S % 4096) = true := by
      rw [wMaskO5_bit _ _ _ (by omega) (Nat.mod_lt _ (by norm_num))] at hbit
      exact hbit
    exact box_sound5 l q τ w.1 w.2 6 (t % 4096) (S % 4096) t S (t % 5) (S % 5) d5 rfl (by omega) hdd hj hτ
      (WL_mono q0 q τ _ _ _ (by omega) hWL) (WU_mono (q1 - 1) q τ _ _ _ (by omega) hWU) hR ht1 ht2 rfl rfl
      rfl rfl hd5.symm hz hn1' hn2'

/-- Per-cell form: separate kernel checks per θ-bin and `D mod 5`. -/
theorem chunk_bound5' (l q0 q1 : ℕ) (hl : 16 ≤ l) (hq : q0 < q1) (L : List (List (ℕ × ℕ × ℕ)))
    (L5 : List (List (ℕ × ℕ))) (Cs : List ℕ) (hok : chunkOK q0 q1 L = true) (hok5 : chunkOK5 q0 q1 L5 = true)
    (hC : ∀ τ < 16, ∀ i < 4, Cs.getD τ 0 ≤ cellCount5 (L.getD τ []) (L5.getD τ []) (i + 1)) :
    ((q1 - q0) * 16 * (2 ^ l) ^ 2 / 20480) * ((2 ^ l / 16) / 20480) * (∑ τ ∈ range 16, Cs.getD τ 0) ≤
      ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  set d5 := 2 ^ l % 5 with hd5
  have hCd : (∑ τ ∈ range 16, Cs.getD τ 0) ≤ chunkCount5 L L5 d5 := by
    rw [chunkCount5, list_range_sum]
    apply Finset.sum_le_sum; intro τ hτ
    rw [Finset.mem_range] at hτ
    rcases pow_two_mod5 l with h | h | h | h <;> rw [← hd5] at h <;> rw [h]
    · exact hC τ hτ 0 (by norm_num)
    · exact hC τ hτ 1 (by norm_num)
    · exact hC τ hτ 2 (by norm_num)
    · exact hC τ hτ 3 (by norm_num)
  exact chunk_bound5 l q0 q1 _ hl hq L L5 hok hok5 hCd

end Tetrahedral
