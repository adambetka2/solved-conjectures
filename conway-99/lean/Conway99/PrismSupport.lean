module

public import Conway99.PrismProfile

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

namespace PrismWeights

variable {m k P C K D F m' k' P' C' K' D' F' : ℚ}

theorem reduce (w : PrismWeights m k P C K D F) (a : m' ≤ m) (b : k' ≤ k) :
    PrismWeights m' k' P C K D F := by
  refine ⟨w.met,w.third,w.cube,w.budget,w.gap,w.fourth,w.fold,?_,?_,?_⟩
  · linarith only [b,w.second]
  · exact fun x y z hx hy hz => a.trans (w.mixed x y z hx hy hz)
  · intro x y z r hz hr hl
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (w.bent x y z r hz hr hl)

theorem interpolate (w : PrismWeights m k P C K D F) (v : PrismWeights m k P' C' K' D' F')
    {r : ℚ} (a : 0 ≤ r) (b : 0 ≤ 1 - r) :
    PrismWeights m k ((1 - r) * P + r * P') ((1 - r) * C + r * C')
      ((1 - r) * K + r * K') ((1 - r) * D + r * D') ((1 - r) * F + r * F') := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (1 - r) * w.met + r * v.met
  · linear_combination (1 - r) * w.third + r * v.third
  · linear_combination (1 - r) * w.cube + r * v.cube
  · linear_combination (1 - r) * w.budget + r * v.budget
  · linear_combination (1 - r) * w.gap + r * v.gap
  · linear_combination (1 - r) * w.fourth + r * v.fourth
  · linear_combination (1 - r) * w.fold + r * v.fold
  · linear_combination (1 - r) * w.second + r * v.second
  · intro x y z hx hy hz
    have l := w.mixed x y z hx hy hz
    have u := v.mixed x y z hx hy hz
    unfold mixedBound at l u ⊢
    linear_combination (1 - r) * l + r * u
  · intro x y z s hz hs hl
    have l := w.bent x y z s hz hs hl
    have u := v.bent x y z s hz hs hl
    unfold bentBound stepBound crossBound at l u ⊢
    linear_combination (1 - r) * l + r * u

end PrismWeights

namespace PrismSupport

theorem free : PrismWeights 716 8 0 5544 38808 0 709632 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 101085352/105907599 := by norm_num
    linear_combination
      12462219/8 * sq_nonneg (y + 4824/17983 * (y * a) + 6512/17983 * (y * b) - 1460/53949) +
      6876017280/2569 * sq_nonneg ((y * a) + 1252989/2170460 * (y * b) - 5737/1302276) +
      4110062101992/542615 * sq_nonneg ((y * b) - 1658095/2224059579) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 58941832774809600/40536701 := by norm_num
    linear_combination
      155056 * sq_nonneg (b - 143/1762 * g + 380/881 * d + 560/2643 * p - 49960/881) +
      13428828/881 * sq_nonneg (g - 9328/53289 * d - 11692/53289 * p + 19188400/53289) +
      3433124464/5921 * sq_nonneg (d + 572498/2786627 * p - 114319280/2786627) +
      749118234480/2786627 * sq_nonneg (p - 779703960/40536701) +
      t

theorem top : PrismWeights 716 8 451 3740 37004 0 729476 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 1134515716/582354078577 := by norm_num
    linear_combination
      12403589/8 * sq_nonneg (y + 312440/1127599 * (y * a) + 419440/1127599 * (y * b) - 30660/1127599) +
      275876648320/102509 * sq_nonneg ((y * a) + 309027505/492636872 * (y * b) - 298605/70376696) +
      64058948643470/8797087 * sq_nonneg ((y * b) - 389908659/582354078577) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 4087242220230769952000/4335229620083 := by norm_num
    linear_combination
      149644 * sq_nonneg (b - 286/3401 * g + 1684/3401 * d + 584/537 * p - 8360/179) +
      51714840/3401 * sq_nonneg (g - 158576/1292871 * d - 267767/1292871 * p + 458968180/1292871) +
      1066332490432/1292871 * sq_nonneg (d - 123711825/3029353666 * p - 51202788250/1514676833) +
      381500206567304/1514676833 * sq_nonneg (p - 266840329653700/4335229620083) +
      t

theorem join : PrismWeights 715 8 451 2928 38628 0 728016 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 997722558456151/1001220922964939 := by norm_num
    linear_combination
      12410085/8 * sq_nonneg (y + 1136952/4136695 * (y * a) + 1546608/4136695 * (y * b) - 22484/827339) +
      11140523780736/4136695 * sq_nonneg ((y * a) + 20789301229/33156320776 * (y * b) - 141745835/33156320776) +
      30036627688948170/4144540097 * sq_nonneg ((y * b) - 654764929973/1001220922964939) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 4737642104286211644864000/8339909701644587 := by norm_num
    linear_combination
      149644 * sq_nonneg (b - 286/3401 * g + 19336/37411 * d + 584/537 * p - 1732640/37411) +
      51714840/3401 * sq_nonneg (g - 225588/2154785 * d - 267767/1292871 * p + 153128580/430957) +
      19511483772744/23702635 * sq_nonneg (d - 25063485480/270992830177 * p - 29050693439600/812978490531) +
      66719277613156696/270992830177 * sq_nonneg (p - 580851873625986700/8339909701644587) +
      t

theorem low : PrismWeights 715 8 571 2928 37188 0 734736 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 4836991440545473/6947096129671757 := by norm_num
    linear_combination
      12390645/8 * sq_nonneg (y + 1150392/4130215 * (y * a) + 1550448/4130215 * (y * b) - 22484/826043) +
      11134574990976/4130215 * sq_nonneg ((y * a) + 148548103603/231970312312 * (y * b) - 977298245/231970312312) +
      208412883890152710/28996289039 * sq_nonneg ((y * b) - 4466537347811/6947096129671757) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 80341823118573388992000/6954051315064907 := by norm_num
    linear_combination
      148204 * sq_nonneg (b - 3146/37051 * g + 19336/37051 * d + 147976/111153 * p - 1627040/37051) +
      563008200/37051 * sq_nonneg (g - 2360028/23458675 * d - 2743453/14075205 * p + 331949308/938347) +
      20855754035784/23458675 * sq_nonneg (d - 30937860680/289663250497 * p - 28957419948400/868989751491) +
      55632410520519256/289663250497 * sq_nonneg (p - 694642314972306700/6954051315064907) +
      t

theorem base : PrismWeights 715 7 693 0 41580 0 731808 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 69243/206167 := by norm_num
    linear_combination
      12394305/8 * sq_nonneg (y + 4904/17885 * (y * a) + 6864/17885 * (y * b) - 4/147) +
      6912335232/2555 * sq_nonneg ((y * a) + 105519/161624 * (y * b) - 6205/1454616) +
      141444993690/20203 * sq_nonneg ((y * b) - 3893/6803511) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 5305377686400/3896999 := by norm_num
    linear_combination
      152306 * sq_nonneg (b - 85/989 * g + 22/43 * d + 4367/2967 * p - 52840/989) +
      15017940/989 * sq_nonneg (g - 506/19865 * d - 10301/59595 * p + 1410992/3973) +
      19569926376/19865 * sq_nonneg (d - 275264/1176643 * p - 35814680/1176643) +
      151234737192/1176643 * sq_nonneg (p - 4010350660/27278993) +
      t

theorem small : PrismWeights 715 7 699 72 41364 0 732384 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 81090597325331/251555292605879 := by norm_num
    linear_combination
      12392757/8 * sq_nonneg (y + 378088/1376973 * (y * a) + 19568/50999 * (y * b) - 112420/4130919) +
      413916868480/152997 * sq_nonneg ((y * a) + 3381471279/5173960856 * (y * b) - 66120131/15521882568) +
      4527995266905822/646745107 * sq_nonneg ((y * b) - 432518481395/754665877817637) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 3011840339112498345600/774795314364509 := by norm_num
    linear_combination
      152234 * sq_nonneg (b - 6545/76117 * g + 38818/76117 * d + 338851/228351 * p - 4062920/76117) +
      1155794220/76117 * sq_nonneg (g - 123354/4586485 * d - 16561967/96316185 * p + 2279556624/6421079) +
      4534145682984/4586485 * sq_nonneg (d - 14493543644/62974245597 * p - 1902075065080/62974245597) +
      18595087544748216/146939906393 * sq_nonneg (p - 115161685913269020/774795314364509) +
      t

theorem high : PrismWeights 715 6 819 1134 37800 0 742644 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 73913807/27041625843 := by norm_num
    linear_combination
      12364821/8 * sq_nonneg (y + 55192/196267 * (y * a) + 75120/196267 * (y * b) - 16060/588801) +
      531043599744/196267 * sq_nonneg ((y * a) + 39056383/58536552 * (y * b) - 2189495/526828968) +
      17036224281090/2439023 * sq_nonneg ((y * b) - 47406425/81124877529) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 30369103513150416000/8651885617 := by norm_num
    linear_combination
      156360 * sq_nonneg (b - 1133/13030 * g + 2594/6515 * d + 63049/39090 * p - 85784/1303) +
      98857206/6515 * sq_nonneg (g - 11352/261527 * d - 38517/261527 * p + 277109680/784581) +
      40714361964/37361 * sq_nonneg (d - 150746324/1130954499 * p - 23744887120/1130954499) +
      16957695809320/125661611 * sq_nonneg (p - 614997600100/8651885617) +
      t

theorem cap : PrismWeights 714 6 849 0 39708 0 740544 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | norm_num)
  · intro a b y _ _ _
    unfold mixedBound
    have t : (0 : ℚ) ≤ 1127155657196850/1242660621672223 := by norm_num
    linear_combination
      12369033/8 * sq_nonneg (y + 383432/1374337 * (y * a) + 530192/1374337 * (y * b) - 112420/4123011) +
      3723129507456/1374337 * sq_nonneg ((y * a) + 17325402521/25855066024 * (y * b) - 324638545/77565198072) +
      22367891190100014/3231883253 * sq_nonneg ((y * b) - 692827417205/1242660621672223) +
      t
  · intro b g d p _ _ _
    unfold bentBound stepBound crossBound
    have t : (0 : ℚ) ≤ 842142817721802558294400/327021564836977 := by norm_num
    linear_combination
      156000 * sq_nonneg (b - 1133/13000 * g + 2783/6500 * d + 65209/39000 * p - 20911/325) +
      49305933/3250 * sq_nonneg (g - 90574/5478437 * d - 2330401/16435311 * p + 5812313480/16435311) +
      6052569536232/5478437 * sq_nonneg (d - 16046456184/84063465781 * p - 1902408392280/84063465781) +
      7848517556087448/84063465781 * sq_nonneg (p - 41426282518982900/327021564836977) +
      t

end PrismSupport

end Conway99.Correspondence
