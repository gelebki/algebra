import Proofs.Uniform.MaskCheck5
import Proofs.Uniform.BoxSound12
import Proofs.Uniform.StripCount3

/-!
# Checker with rule 445 mod 12 on the class `n ≡ 1 (mod 4)` (residues mod 4096 and mod 3, `D mod 9`)

Certificate: base witness lists `L` (as `MaskCheck4`) and (4,4,5) witnesses `L5 = (j, dd)` per θ-bin.  The count
runs over rows `a ≡ 1 (mod 4)` (`t ≡ 1 ⇔ n ≡ 1 mod 4`), `t mod 5`, `S mod 5`, for each `D mod 5 ∈ {1,2,3,4}`.
-/

namespace Tetrahedral

open Simplex Finset

def P12 (dd c : ℕ) : Bool := c % 2 ^ dd == 0 && (c / 2 ^ dd) % 4 == 1 && (c / 2 ^ dd) % 256 != 1

def RmO12 : ℕ → ℕ
  | 0 => 139251850855087000892233694762216584343995233206317837384564464437860521062856288543009673867549594155945658429940665428713292084288446917778789536518938614660058887539189061088322685461433119503797277612068940155201850650580499529843852230939259711109198418568676414035566934953957210558205610527476598618269038908705593632797003457768165973016670077213316662159816070383556892181611025963103911761923572912253291480133868917281919771590207615908891358219678668340706521330852845585992506868205889583851932414628625151194904368074073941986407247687010424062829140819631342925119197892831437815625271544501535997789693305055617078452688187865790976234109509578063546643754167725186754106350492723125964348389814777370207180426279772619698209650898060072624596610628108102260131911395187404709747611397265374712331066356139307199749972386658411332250318561587691527863702731841433912413027891336001259512784945574279684892765198110464498538291567314466435604858325701497759401627878079984847342213397254090811123398320568126864460833002814760808078571270728420568679603800909931333764476535694457294526751636237300040469072021181553670115147159180276828059739446342422254549154247203656661258943393478032547685941421150905071868977696
  | 1 => 16382570688833764810851022913201951099293556847802098515831113463277708360338156185863949991137216601425727164148066868046863897069581076192364487652570124156160261378543138017568021230458540478840799541251287740387897213198727232750262905461818033163754272100387509602903638628017941802636578032689863342950301316007657811491691882393518534362489449944401243036756362109745151422404839966369566374713525983263511725375451082446055081148194484622564366221535986769320481465577382427009411599879783737257849907416083841244896271933277320238542628082169843602911791197193950677082518659487811130811140857528913173311750819551254360425282728199154740045107309590456071107728262980174757192146932181913102005367831626089462924639092166936892577431524183096257147351881059476559304940098273172597306956195972374675715468339650743046242462043894373252783491770341537786107238080211954077211079360646846554456450518380204326517637919245673290160927846243078815093216645356141857118990985028724324701887073155917157109122125987912125362282315725437585628505612887177703628565441685972356714254960722726980722280958901916613868447944341111023023113375615489661938098501189154814303938955113695633356809862882494087021310302717556047560836096
  | 2 => 254981644962393226628031485030380561856709055996919821258071804875917639849621107951189883130540336208960734072343453199172978942717215193655478407043897832412227231627364919103468153538569306371112369271224462342595881611816028136579802471191170914472402937961285713971779122298648016263546008156520461707717564066910587902390943980486757807615145804956858871672854311449127950346008393968754781308010441161327667478732287107045734891195440300166270590877673460522669622986214267655091628225170570478731382889875258370227162603124214401316360770743106632200686938740489376271714682693653770044785454467140138100408074454034660150633320341357892810540925756938641595218719494226623354254949171585028356450218875961219820708562797368348700511538151722338130538296659171193138677407629840599737862892775666980726287762222879921941064742335274880360664108861337501351618296634870134579093820525218956493411488529970106533155084087985220893735118261562208299988585420788475918211940639985398284778441307766406374807679267084734651917592569306793871204786921981303379559424418742992882535666883406945840386823492520017985678005311862573310000887444297637587025140031206946839069091010276136727917590229917699549686758815763491577659392
  | 3 => 62250428298492326869531772288723758940863098645814076630440039641953129340585283537834171995798486036031123566191544489170509225070959047537843577104572460115593263439550768354601072014543065778686816734662730937966860030044958575846877939775374744519255489378222552505431526569393903599748785121447844558199797974964961327651368726273084880566824511775194508935503974376462186868430842001588475233936239298728032484470284867697748362930544699152525467047973969400236411990603719830908157297403690906241698168068543066884856186523006338145892715466979156196964134081647352832952795642860782311248035822975915417077501267591601899905796585175179612094641098011971497103499684237932923850709739837271484071567199338435025083459968766675836718610023794437799331340329215644638869644136153828120763761765667858521376182708484030819304478547873231510707367046167449689086841206765380549650365758206197345097622475477029715072581488808221725702691667884381689518096370054032749969815792614019350300025688466305787543075145061262338071498955808352709806922209669384880504660613709368455954497078340059783949173173319489212163925118582522735548837281237510233997472142420797409644111109739878340428105182786809682287585962863452225536
  | 4 => 3710414664983661150004824752898062005630436178226481992557218334587007476157235239988265743231434999497731363737793645237073469064452696383287026396832317903814734317527679349586878690434653812299755232356000665520205046555796719356673777388833034133561041938900931622481331969444525277263290182181484537366233706526643688173989464005436810064052758959680105403021190324181953797614281474331479562808805540591844072433316347584432743798426049571628791744041383364801094426026907249047789028633282483407434133723870127321838647226814873362549967550904652205183675074884213332634349901214710057355646768893625050737877647207059641093710193733011248202046713643469735819228021800863088004061994600591997356942380307595541954803936094065314762404155036590312698508495039856459864929904895692843429131062946474913487901471564219862459853611452392273731357432993936754333519760026994240669796110298443426052242730178782353423897068252669781338825565282069743175272731740121275754464617248824076207735959484937010349892486943218550853478132193215587789797495090534389275013338732599721957221590765375087443829843807236349087509885110307277568423619621231475132383846559692750642715824205908707002061436403390452065191652753408
  | _ => 0

lemma tab12_ok : ((List.range 5).all fun dd => Nat.blt (RmO12 dd) (2 ^ 4096) &&
    (List.range 4096).all fun c => (RmO12 dd).testBit c == P12 dd c) = true := by
  decide +kernel

lemma tab12_lt (dd : ℕ) (hd : dd < 5) : RmO12 dd < 2 ^ 4096 := by
  have := tab12_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at this
  exact (this dd hd).1

lemma tab12_bit (dd c : ℕ) (hd : dd < 5) (hc : c < 4096) : (RmO12 dd).testBit c = P12 dd c := by
  have := tab12_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
  exact (this dd hd).2 c hc

def wMask12 (r : ℕ) (w : ℕ × ℕ) : ℕ := rot4 (RmO12 w.2) (shK4 w.1 w.2 6 r)

lemma wMask12_bit (a b : ℕ) (w : ℕ × ℕ) (hd : w.2 < 5) (hb : b < 4096) :
    (wMask12 (a ^ 2 % 1024) w).testBit b = resO12 w.1 w.2 a b := by
  unfold wMask12
  rw [rot4_bit _ _ _ (tab12_lt _ hd) (by unfold shK4; exact Nat.mod_lt _ (by norm_num)) hb,
    tab12_bit _ _ hd (Nat.mod_lt _ (by norm_num)), resO12, ← resC4_row]
  rfl

def uMask3 (ws : List (ℕ × ℕ)) (r t3 s3 d9 : ℕ) : ℕ :=
  ws.foldl (fun acc w => acc ||| (if Z9 w.1 w.2 t3 s3 d9 = (3 * 2 ^ w.2) % 9 then wMask12 r w else 0)) 0

lemma uMask3_bit (ws : List (ℕ × ℕ)) (r t3 s3 d9 b : ℕ) :
    (uMask3 ws r t3 s3 d9).testBit b = ws.any (fun w => Z9 w.1 w.2 t3 s3 d9 == (3 * 2 ^ w.2) % 9 && (wMask12 r w).testBit b) := by
  unfold uMask3
  have : ∀ (init : ℕ), (ws.foldl (fun acc w => acc ||| (if Z9 w.1 w.2 t3 s3 d9 = (3 * 2 ^ w.2) % 9 then wMask12 r w else 0)) init).testBit b
      = (init.testBit b || ws.any (fun w => Z9 w.1 w.2 t3 s3 d9 == (3 * 2 ^ w.2) % 9 && (wMask12 r w).testBit b)) := by
    induction ws with
    | nil => intro init; simp
    | cons w ws ih =>
      intro init
      simp only [List.foldl, ih, Nat.testBit_lor, List.any_cons, Bool.or_assoc]
      congr 2
      by_cases h : Z9 w.1 w.2 t3 s3 d9 = (3 * 2 ^ w.2) % 9 <;> simp [h]
  rw [this]; simp

def cellCount12 (ws : List (ℕ × ℕ × ℕ)) (w5 : List (ℕ × ℕ)) (d9 : ℕ) : ℕ :=
  (rowL4o.map fun x => x.2 * ((List.range 3).map fun t3 => ((List.range 3).map fun s3 =>
    pcS4 (uMask4 ws x.1 ||| uMask3 w5 x.1 t3 s3 d9)).sum).sum).sum

def chunkCount12 (L : List (List (ℕ × ℕ × ℕ))) (L5 : List (List (ℕ × ℕ))) (d9 : ℕ) : ℕ :=
  ((List.range 16).map fun τ => cellCount12 (L.getD τ []) (L5.getD τ []) d9).sum

def good12 (L : List (List (ℕ × ℕ × ℕ))) (L5 : List (List (ℕ × ℕ))) (d9 τ a b t3 s3 : ℕ) : Bool :=
  a % 4 == 1 && ((L.getD τ []).any (fun w => (wMask4 (a ^ 2 % 1024) w).testBit b) ||
    (L5.getD τ []).any (fun w => Z9 w.1 w.2 t3 s3 d9 == (3 * 2 ^ w.2) % 9 && (wMask12 (a ^ 2 % 1024) w).testBit b))

set_option linter.constructorNameAsVariable false in
lemma crt_sum3 (F : ℕ → ℕ → ℕ) : ∑ y ∈ range 12288, F (y % 4096) (y % 3) = ∑ a ∈ range 4096, ∑ t3 ∈ range 3, F a t3 := by
  rw [← Finset.sum_product' (f := fun a t3 => F a t3)]
  refine Finset.sum_nbij' (fun y => (y % 4096, y % 3)) (fun p => (8193 * p.1 + 4096 * p.2) % 12288) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
  · intro y hy; simp only [Finset.mem_range] at hy ⊢; omega
  · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp; ext <;> simp <;> omega
  · intro y _; rfl

lemma count_b3 (ws : List (ℕ × ℕ × ℕ)) (w5 : List (ℕ × ℕ)) (r t3 s3 d9 : ℕ) :
    ((range 4096).filter (fun b => ((ws.any fun w => (wMask4 r w).testBit b) ||
      w5.any (fun w => Z9 w.1 w.2 t3 s3 d9 == (3 * 2 ^ w.2) % 9 && (wMask12 r w).testBit b)) = true)).card
      = pcS4 (uMask4 ws r ||| uMask3 w5 r t3 s3 d9) := by
  rw [pcS4_eq]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro b _
  rw [Nat.testBit_lor, uMask3_bit]
  simp only [uMask4, foldl_lor_bit, Nat.zero_testBit, Bool.false_or]

lemma cell12_eq (ws : List (ℕ × ℕ × ℕ)) (w5 : List (ℕ × ℕ)) (d9 : ℕ) :
    ∑ y ∈ range 12288, ((range 12288).filter (fun x =>
      (y % 4096 % 4 == 1 && ((ws.any fun w => (wMask4 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096)) ||
        w5.any (fun w => Z9 w.1 w.2 (y % 3) (x % 3) d9 == (3 * 2 ^ w.2) % 9 && (wMask12 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096))))
        = true)).card = cellCount12 ws w5 d9 := by
  let P : ℕ → ℕ → ℕ → ℕ → Bool := fun r b t3 s3 => (ws.any fun w => (wMask4 r w).testBit b) ||
    w5.any (fun w => Z9 w.1 w.2 t3 s3 d9 == (3 * 2 ^ w.2) % 9 && (wMask12 r w).testBit b)
  have h1 : ∀ a t3, ((range 12288).filter (fun x => (a % 4 == 1 && P (a ^ 2 % 1024) (x % 4096) t3 (x % 3)) = true)).card
      = if a % 4 = 1 then ∑ s3 ∈ range 3, ((range 4096).filter (fun b => P (a ^ 2 % 1024) b t3 s3 = true)).card else 0 := by
    intro a t3
    rw [Finset.card_filter]
    rw [crt_sum3 (fun b s3 => if (a % 4 == 1 && P (a ^ 2 % 1024) b t3 s3) = true then 1 else 0)]
    rw [Finset.sum_comm]
    by_cases ha : a % 4 = 1
    · rw [if_pos ha]; apply Finset.sum_congr rfl; intro s3 _
      rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro b _; simp [ha]
    · rw [if_neg ha]; apply Finset.sum_eq_zero; intro s3 _; apply Finset.sum_eq_zero; intro b _; simp [ha]
  have h0 : ∀ y ∈ range 12288, ((range 12288).filter (fun x =>
      (y % 4096 % 4 == 1 && ((ws.any fun w => (wMask4 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096)) ||
        w5.any (fun w => Z9 w.1 w.2 (y % 3) (x % 3) d9 == (3 * 2 ^ w.2) % 9 && (wMask12 ((y % 4096) ^ 2 % 1024) w).testBit (x % 4096))))
        = true)).card
      = (fun a t3 => ((range 12288).filter (fun x => (a % 4 == 1 && P (a ^ 2 % 1024) (x % 4096) t3 (x % 3)) = true)).card)
          (y % 4096) (y % 3) := fun y _ => rfl
  refine (Finset.sum_congr rfl h0).trans ?_
  refine (crt_sum3 (fun a t3 => ((range 12288).filter (fun x => (a % 4 == 1 && P (a ^ 2 % 1024) (x % 4096) t3 (x % 3)) = true)).card)).trans ?_
  simp only [h1]
  have h2 : ∀ a ∈ range 4096, ∑ t3 ∈ range 3, (if a % 4 = 1 then ∑ s3 ∈ range 3,
      ((range 4096).filter (fun b => P (a ^ 2 % 1024) b t3 s3 = true)).card else 0)
      = if a % 4 = 1 then (fun r => ∑ t3 ∈ range 3, ∑ s3 ∈ range 3, pcS4 (uMask4 ws r ||| uMask3 w5 r t3 s3 d9))
          (a ^ 2 % 1024) else 0 := by
    intro a _
    by_cases ha : a % 4 = 1
    · simp only [if_pos ha]; apply Finset.sum_congr rfl; intro t3 _; apply Finset.sum_congr rfl; intro s3 _
      exact count_b3 ws w5 _ t3 s3 d9
    · simp [ha]
  refine (Finset.sum_congr rfl h2).trans ?_
  refine (rows_sum4o (fun r => ∑ t3 ∈ range 3, ∑ s3 ∈ range 3, pcS4 (uMask4 ws r ||| uMask3 w5 r t3 s3 d9))).trans ?_
  rw [cellCount12]
  refine congrArg List.sum (List.map_congr_left (fun x _ => ?_))
  simp only [list_range_sum]

lemma pow_two_mod9 (l : ℕ) : 2 ^ l % 9 = 1 ∨ 2 ^ l % 9 = 2 ∨ 2 ^ l % 9 = 4 ∨ 2 ^ l % 9 = 8 ∨ 2 ^ l % 9 = 7 ∨
    2 ^ l % 9 = 5 := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ]; omega

def D9s : List ℕ := [1, 2, 4, 8, 7, 5]

/-- **Chunk bound with rule 445 mod 12, class `n ≡ 1 (mod 4)`.** -/
theorem chunk_bound12 (l q0 q1 C : ℕ) (hl : 16 ≤ l) (hq : q0 < q1) (L : List (List (ℕ × ℕ × ℕ)))
    (L5 : List (List (ℕ × ℕ))) (hok : chunkOK q0 q1 L = true) (hok5 : chunkOK5 q0 q1 L5 = true)
    (hCd0 : C ≤ chunkCount12 L L5 (2 ^ l % 9)) :
    ((q1 - q0) * 16 * (2 ^ l) ^ 2 / 12288) * ((2 ^ l / 16) / 12288) * C ≤
      ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  set d9 := 2 ^ l % 9 with hd9
  have hCd : C ≤ chunkCount12 L L5 d9 := hCd0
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
  have hcnt : chunkCount12 L L5 d9 = ∑ τ ∈ range 16, ∑ y ∈ range 12288,
      ((range 12288).filter (fun x => good12 L L5 d9 τ (y % 4096) (x % 4096) (y % 3) (x % 3) = true)).card := by
    rw [chunkCount12, list_range_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [← cell12_eq]; rfl
  refine le_trans (Nat.mul_le_mul_left _ (hCd.trans hcnt.le))
    (strip_count3 (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n) l q0 q1 hl hq.le (good12 L L5 d9) ?_)
  intro t S ht hn1 hn2 hg
  set D := 2 ^ l with hD
  have hD0 : 0 < D := by positivity
  set τ := 16 * t / D with hτdef
  have hτ : τ < 16 := by rw [hτdef, Nat.div_lt_iff_lt_mul hD0]; omega
  simp only [good12, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hg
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
    have hR : resO12 w.1 w.2 (t % 4096) (S % 4096) = true := by
      rw [wMask12_bit _ _ _ (by omega) (Nat.mod_lt _ (by norm_num))] at hbit
      exact hbit
    exact box_sound12 l q τ w.1 w.2 6 (t % 4096) (S % 4096) t S (t % 3) (S % 3) d9 rfl (by omega) hdd hj hτ
      (WL_mono q0 q τ _ _ _ (by omega) hWL) (WU_mono (q1 - 1) q τ _ _ _ (by omega) hWU) hR ht1 ht2 rfl rfl
      rfl rfl hd9.symm hz hn1' hn2'

/-- Per-cell form: separate kernel checks per θ-bin and `D mod 9`. -/
theorem chunk_bound12' (l q0 q1 : ℕ) (hl : 16 ≤ l) (hq : q0 < q1) (L : List (List (ℕ × ℕ × ℕ)))
    (L5 : List (List (ℕ × ℕ))) (Cs : List ℕ) (hok : chunkOK q0 q1 L = true) (hok5 : chunkOK5 q0 q1 L5 = true)
    (hC : ∀ τ < 16, ∀ i < 6, Cs.getD τ 0 ≤ cellCount12 (L.getD τ []) (L5.getD τ []) (D9s.getD i 0)) :
    ((q1 - q0) * 16 * (2 ^ l) ^ 2 / 12288) * ((2 ^ l / 16) / 12288) * (∑ τ ∈ range 16, Cs.getD τ 0) ≤
      ((Ico ((200 + q0) * 16 * (2 ^ l) ^ 3) ((200 + q1) * 16 * (2 ^ l) ^ 3)).filter
        (fun n => n % 4 = 1 ∧ SumOfAtMost 3 7 n)).card := by
  set d9 := 2 ^ l % 9 with hd9
  have hCd : (∑ τ ∈ range 16, Cs.getD τ 0) ≤ chunkCount12 L L5 d9 := by
    rw [chunkCount12, list_range_sum]
    apply Finset.sum_le_sum; intro τ hτ
    rw [Finset.mem_range] at hτ
    rcases pow_two_mod9 l with h | h | h | h | h | h <;> rw [← hd9] at h <;> rw [h]
    · exact hC τ hτ 0 (by norm_num)
    · exact hC τ hτ 1 (by norm_num)
    · exact hC τ hτ 2 (by norm_num)
    · exact hC τ hτ 3 (by norm_num)
    · exact hC τ hτ 4 (by norm_num)
    · exact hC τ hτ 5 (by norm_num)
  exact chunk_bound12 l q0 q1 _ hl hq L L5 hok hok5 hCd

end Tetrahedral
