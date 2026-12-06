import Mathlib

/-!
# SWAR popcount on 1024-bit words, verified

`pcS x = #{i < 1024 : bit i of x}` computed with ten mask-and-add steps (kernel-accelerated `&&&`, `>>>`, `+`).
-/

namespace Tetrahedral

open Finset

def swM : ℕ → ℕ
  | 0 => 59923104495410530257643506359634157787265899298076885757810027052577558601833654377569492440802512007040037959957131119219596589604805540830949143546491374792589297808288495092100739867082031373151027650695001922946050227447487627157971036846942412387783503561528766079982415312826572101611785443208074712405
  | 1 => 35953862697246318154586103815780494672359539578846131454686016231546535161100192626541695464481507204224022775974278671531757953762883324498569486127894824875553578684973097055260443920249218823890616590417001153767630136468492576294782622108165447432670102136917259647989449187695943260967071265924844827443
  | 2 => 10574665499190093574878265828170733727164570464366509251378240068101922106205939007806381018965149177712947875286552550450517045224377448381932201802322007316339287848521499133900130564779182007026651938357941515814008863667203698910230182972989837480197088863799194014114543878734100959107962137036719066895
  | 3 => 699491492164325255925799685131916238761858746670158199507510043415302240488330595847114697752558505918755306925569623959761827894219519931878783776807292312753960674804924067222965835024303868169078143782431929061627045456585458682777872025450689638767900819784382483423919244896808234649164810621105930495
  | 4 => 2743020179230535281946541939345750848555742525508196244463891865018732560317087494586393599377565894397365059124943060525486210366883083181910179450378780297812958991483673120165741788626975511839923752263378027203536180819116878732226270817108308850929253867045887029310881577406346282326553799069597695
  | 5 => 41855804958468253215416862131907979778454107725009450118155365586182407620204276291770907358880301160328046586258184810029483623519757063820280685745923183539846145986816692000600865017772938381340388341514537443249396336985068988168808660090905282896115730467361995897392102061092763730264872452095
  | 6 => 9745314011399999079825087856739523064552525976596965881551925397018201298194122315297074087275581256833590487601395744005744951780045343217449061696331431509203394542567385587901876228620663761300800549174547043425925390537456083938846363324592488964804017437595582105683670264434074320895
  | 7 => 528294531135665246352339784916516606517294807943820813192811729538211400001472535897918181471736777028254044331895631613250787768007518677792952317086889741124906620767309129894662251090542585738100845990744019557890744873615362666431441255911497635040213580733791338495
  | 8 => 1552518092300708935148979488462502555256886017116696611139052038026050952686363478522948466231546903925489524851003593840350987650737090830000565511011107708019742339038878425693560262461319812044393910951468561638530421117939613695
  | 9 => 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095
  | _ => 0

def swStep (k x : ℕ) : ℕ := (x &&& swM k) + ((x >>> 2 ^ k) &&& swM k)

def pcS (x : ℕ) : ℕ :=
  swStep 9 (swStep 8 (swStep 7 (swStep 6 (swStep 5 (swStep 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x))))))))) % 2 ^ 1024

lemma swM_ok : ((List.range 10).all fun k => Nat.blt (swM k) (2 ^ 1024) &&
    (List.range 1024).all fun p => (swM k).testBit p == decide (p % 2 ^ (k + 1) < 2 ^ k)) = true := by
  decide +kernel

lemma swM_bit (k p : ℕ) (hk : k < 10) (hp : p < 1024) : (swM k).testBit p = decide (p % 2 ^ (k + 1) < 2 ^ k) := by
  have := swM_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
  exact (this k hk).2 p hp

def lane (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

def LS (w n x : ℕ) : ℕ := ∑ i ∈ range n, lane w x i

lemma lane_succ (w x i : ℕ) : lane w x (i + 1) = lane w (x / 2 ^ w) i := by
  unfold lane; rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring

lemma LS_succ (w n x : ℕ) : LS w (n + 1) x = x % 2 ^ w + LS w n (x / 2 ^ w) := by
  unfold LS; rw [Finset.sum_range_succ']
  simp only [lane_succ]; rw [add_comm]; congr 1; simp [lane]

lemma LS_add (w n a b : ℕ) (h : ∀ i < n, lane w a i + lane w b i < 2 ^ w) : LS w n (a + b) = LS w n a + LS w n b := by
  induction n generalizing a b with
  | zero => simp [LS]
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp only [lane, mul_zero, pow_zero, Nat.div_one] at h0
    have hpos : 0 < 2 ^ w := by positivity
    rw [LS_succ, LS_succ, LS_succ, Nat.add_mod, Nat.mod_eq_of_lt h0, Nat.add_div hpos, if_neg (by omega),
      add_zero, ih]
    · ring
    · intro i hi
      have := h (i + 1) (by omega)
      rwa [lane_succ, lane_succ] at this

lemma LS_regroup (w n x : ℕ) : LS w (2 * n) x = ∑ i ∈ range n, (lane w x (2 * i) + lane w x (2 * i + 1)) := by
  induction n with
  | zero => simp [LS]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    unfold LS at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

lemma lane_bit (w x i j : ℕ) : (lane w x i).testBit j = (decide (j < w) && x.testBit (w * i + j)) := by
  unfold lane; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

lemma lane_even (k x i : ℕ) (hk : k < 10) (hi : i < 2 ^ (9 - k)) :
    lane (2 ^ (k + 1)) (x &&& swM k) i = lane (2 ^ k) x (2 * i) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [lane_bit, lane_bit, Nat.testBit_land]
  have hW : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hN : 2 ^ k * 2 ^ (9 - k) = 512 := by rw [← pow_add, show k + (9 - k) = 9 by omega]; norm_num
  by_cases hj : j < 2 ^ (k + 1)
  · have hp : 2 ^ (k + 1) * i + j < 1024 := by
      rw [hW]; have : i + 1 ≤ 2 ^ (9 - k) := hi; nlinarith
    rw [swM_bit k _ hk hp]
    have hm : (2 ^ (k + 1) * i + j) % 2 ^ (k + 1) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hm, show 2 ^ (k + 1) * i = 2 ^ k * (2 * i) by rw [hW]; ring]
    by_cases hj2 : j < 2 ^ k <;> simp [hj, hj2]
  · have : ¬ j < 2 ^ k := by omega
    simp [hj, this]

lemma lane_odd (k x i : ℕ) (hk : k < 10) (hi : i < 2 ^ (9 - k)) :
    lane (2 ^ (k + 1)) ((x >>> 2 ^ k) &&& swM k) i = lane (2 ^ k) x (2 * i + 1) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [lane_bit, lane_bit, Nat.testBit_land, Nat.testBit_shiftRight]
  have hW : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  by_cases hj : j < 2 ^ (k + 1)
  · have hp : 2 ^ (k + 1) * i + j < 1024 := by
      have h9 : 2 ^ k * 2 ^ (9 - k) = 512 := by rw [← pow_add, show k + (9 - k) = 9 by omega]; norm_num
      rw [hW]; have : i + 1 ≤ 2 ^ (9 - k) := hi; nlinarith
    have hm : (2 ^ (k + 1) * i + j) % 2 ^ (k + 1) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [swM_bit k _ hk hp, hm,
      show 2 ^ k + (2 ^ (k + 1) * i + j) = 2 ^ k * (2 * i + 1) + j by rw [hW]; ring]
    by_cases hj2 : j < 2 ^ k <;> simp [hj, hj2]
  · have : ¬ j < 2 ^ k := by omega
    simp [hj, this]

lemma lane_lt (w x i : ℕ) : lane w x i < 2 ^ w := Nat.mod_lt _ (by positivity)

lemma LS_step (k x : ℕ) (hk : k < 10) :
    LS (2 ^ k) (2 * 2 ^ (9 - k)) x = LS (2 ^ (k + 1)) (2 ^ (9 - k)) (swStep k x) := by
  unfold swStep
  rw [LS_add, LS_regroup]
  · unfold LS; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    rw [lane_even k x i hk hi, lane_odd k x i hk hi]
  · intro i hi
    rw [lane_even k x i hk hi, lane_odd k x i hk hi]
    have h1 := lane_lt (2 ^ k) x (2 * i)
    have h2 := lane_lt (2 ^ k) x (2 * i + 1)
    have : 2 * 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) := by
      rw [← pow_succ']; apply Nat.pow_le_pow_right (by norm_num)
      rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    omega

lemma LS_one_eq_card (x n : ℕ) : LS 1 n x = ((range n).filter (fun i => x.testBit i = true)).card := by
  unfold LS; rw [Finset.card_filter]
  apply Finset.sum_congr rfl; intro i _
  simp only [lane, one_mul, pow_one]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

theorem pcS_eq (x : ℕ) : pcS x = ((range 1024).filter (fun i => x.testBit i = true)).card := by
  rw [← LS_one_eq_card]
  have s0 := LS_step 0 x (by norm_num)
  have s1 := LS_step 1 (swStep 0 x) (by norm_num)
  have s2 := LS_step 2 (swStep 1 (swStep 0 x)) (by norm_num)
  have s3 := LS_step 3 (swStep 2 (swStep 1 (swStep 0 x))) (by norm_num)
  have s4 := LS_step 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x)))) (by norm_num)
  have s5 := LS_step 5 (swStep 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x))))) (by norm_num)
  have s6 := LS_step 6 (swStep 5 (swStep 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x)))))) (by norm_num)
  have s7 := LS_step 7 (swStep 6 (swStep 5 (swStep 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x))))))) (by norm_num)
  have s8 := LS_step 8 (swStep 7 (swStep 6 (swStep 5 (swStep 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x)))))))) (by norm_num)
  have s9 := LS_step 9 (swStep 8 (swStep 7 (swStep 6 (swStep 5 (swStep 4 (swStep 3 (swStep 2 (swStep 1 (swStep 0 x))))))))) (by norm_num)
  norm_num at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]
  simp [LS, lane, pcS]

end Tetrahedral
