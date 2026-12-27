module

public import MassGap.ThermalBridge
public import MassGap.VolumeGap

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge

namespace Results.YMCubeDoubling

def cubeDefect (Z : Table) (n : ℕ) : ℝ := 16 * Z n n n n - Z (2 * n) (2 * n) (2 * n) (2 * n)

def fold (Z : Table) (a b c t : ℕ) : ℝ := 2 * Z a b c t - Z a b c (2 * t)

variable {Z : Table} (H : Tori Z) {a b c t n : ℕ}

lemma thermal_nonneg (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) : 0 ≤ H.thermal a b c t :=
  (H.box.first b c hb hc).pos a t ha ht

lemma thermal_square (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) :
    exp (H.thermal a b c (2 * t)) - 1 ≤ (exp (H.thermal a b c t) - 1) ^ 2 := by
  have h1 := H.trace a b c t ha hb hc ht
  have pos : ∀ i, 0 ≤ (H.r a b c i) ^ t := fun i => pow_nonneg (H.ratios a b c ha hb hc i).1 t
  rw [sq]
  refine hasSum_le ?_ (H.trace a b c (2 * t) ha hb hc (by omega)) (h1.mul_left _)
  intro i
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_right
    ((h1.summable.le_tsum i fun j _ => pos j).trans_eq h1.tsum_eq) (pos i)

lemma fold_eq : fold Z a b c t = 2 * H.thermal a b c t - H.thermal a b c (2 * t) := by
  unfold fold Tori.thermal
  push_cast
  ring

lemma thermal_le_fold (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) :
    H.thermal a b c t ≤ fold Z a b c t := by
  rw [fold_eq H]
  linarith only [(H.box.first b c hb hc).anti a t (2 * t) ha ht (by omega)]

include H in
lemma fold_nonneg (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) : 0 ≤ fold Z a b c t :=
  (thermal_nonneg H ha hb hc ht).trans (thermal_le_fold H ha hb hc ht)

include H in
theorem fold_double (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) :
    fold Z a b c (2 * t) ≤
      (exp (fold Z a b c t) - 1) ^ 2 * (1 + (exp (fold Z a b c t) - 1) ^ 2) ^ 2 / 2 := by
  set y := exp (H.thermal a b c t) - 1
  set v := exp (fold Z a b c t) - 1
  have y0 : 0 ≤ y := sub_nonneg.mpr (one_le_exp (thermal_nonneg H ha hb hc ht))
  have yv : y ≤ v := sub_le_sub_right (exp_monotone (thermal_le_fold H ha hb hc ht)) 1
  have sq1 := thermal_square H ha hb hc ht
  have eq : exp (fold Z a b c t) * exp (H.thermal a b c (2 * t)) = (1 + y) ^ 2 := by
    rw [fold_eq H, ← exp_add, show (1 + y) = exp (H.thermal a b c t) by unfold y; ring, sq, ← exp_add]
    congr 1
    ring
  have key : 2 * y ≤ v * (1 + y ^ 2) := by
    have := mul_le_mul_of_nonneg_left (show exp (H.thermal a b c (2 * t)) ≤ 1 + y ^ 2 by linarith only [sq1])
      (exp_pos (fold Z a b c t)).le
    rw [eq] at this
    unfold v
    linarith only [this]
  have v0 := y0.trans yv
  have half : y ≤ v * (1 + v ^ 2) / 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 yv 2) v0
    linarith only [this, key]
  have small : H.thermal a b c (2 * t) ≤ y ^ 2 := by
    linarith only [sq1, add_one_le_exp (H.thermal a b c (2 * t))]
  have up : fold Z a b c (2 * t) ≤ 2 * H.thermal a b c (2 * t) := by
    rw [fold_eq H]
    linarith only [thermal_nonneg H ha hb hc (show 3 ≤ 2 * (2 * t) by omega)]
  have := pow_le_pow_left₀ y0 half 2
  calc fold Z a b c (2 * t) ≤ 2 * y ^ 2 := by linarith only [small, up]
    _ ≤ 2 * (v * (1 + v ^ 2) / 2) ^ 2 := by linarith only [this]
    _ = _ := by ring

lemma exp_sub_one_le {u U : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ U) (hU : U ≤ 1 / 8) :
    exp u - 1 ≤ (1 + U / 2 + U ^ 2 / 5) * u := by
  have e := exp_bound' h0 (by linarith) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  have h3 : u ^ 2 * u ≤ U ^ 2 * u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) h0
  have h4 : u ^ 3 * u ≤ u ^ 3 * (1 / 8) := mul_le_mul_of_nonneg_left (h1.trans hU) (by positivity)
  have h5 : 0 ≤ u ^ 3 := by positivity
  linarith only [e, h2, h3, h4, h5]

lemma square_rate {u U k : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ U) (hU : U ≤ 1 / 8)
    (hk : (1 + U / 2 + U ^ 2 / 5) ^ 2 * (1 + ((1 + U / 2 + U ^ 2 / 5) * U) ^ 2) ^ 2 / 2 ≤ k) :
    (exp u - 1) ^ 2 * (1 + (exp u - 1) ^ 2) ^ 2 / 2 ≤ k * u ^ 2 := by
  set s := 1 + U / 2 + U ^ 2 / 5
  have hU0 := h0.trans h1
  have s0 : 0 ≤ s := by positivity
  have v0 : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp h0)
  have v1 : exp u - 1 ≤ s * u := exp_sub_one_le h0 h1 hU
  have v2 : exp u - 1 ≤ s * U := v1.trans (mul_le_mul_of_nonneg_left h1 s0)
  calc _ ≤ (s * u) ^ 2 * (1 + (s * U) ^ 2) ^ 2 / 2 := by gcongr
    _ = (s ^ 2 * (1 + (s * U) ^ 2) ^ 2 / 2) * u ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (sq_nonneg u)

lemma fold_rate {z w k : ℝ} (h1 : z ≤ 1 / 70) (w0 : 0 ≤ w) (hU : w / 70 ≤ 1 / 8)
    (hk : (1 + w / 70 / 2 + (w / 70) ^ 2 / 5) ^ 2 *
      (1 + ((1 + w / 70 / 2 + (w / 70) ^ 2 / 5) * (w / 70)) ^ 2) ^ 2 / 2 * w ^ 2 ≤ k)
    {u : ℝ} (u0 : 0 ≤ u) (hu : u ≤ w * z) :
    (exp u - 1) ^ 2 * (1 + (exp u - 1) ^ 2) ^ 2 / 2 ≤ k * z ^ 2 := by
  have h := square_rate u0 (hu.trans (by linarith only [mul_le_mul_of_nonneg_left h1 w0] : w * z ≤ w / 70)) hU le_rfl
  refine h.trans ?_
  have := pow_le_pow_left₀ u0 hu 2
  calc _ ≤ _ * (w * z) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ * w ^ 2 * z ^ 2 := by ring
    _ ≤ k * z ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg z)

include H in
lemma cubeDefect_eq (hn : 3 ≤ n) : cubeDefect Z n =
    8 * fold Z n n n n + 4 * fold Z (2 * n) n n n + 2 * fold Z (2 * n) (2 * n) n n +
      fold Z (2 * n) (2 * n) (2 * n) n := by
  have h2 : 3 ≤ 2 * n := by omega
  unfold cubeDefect fold
  rw [(H.axes n n n (2 * n) hn hn hn h2).1, (H.axes (2 * n) n n (2 * n) h2 hn hn h2).2.1,
    (H.axes (2 * n) (2 * n) n (2 * n) h2 h2 hn h2).2.2]
  ring

include H in
lemma fold_le_cubeDefect (hn : 3 ≤ n) : fold Z (2 * n) (2 * n) (2 * n) n ≤ cubeDefect Z n := by
  have h2 : 3 ≤ 2 * n := by omega
  rw [cubeDefect_eq H hn]
  linarith only [fold_nonneg H hn hn hn hn, fold_nonneg H h2 hn hn hn, fold_nonneg H h2 h2 hn hn]

include H in
theorem cubeDefect_double (hn : 3 ≤ n) (small : cubeDefect Z n ≤ 1 / 70) :
    cubeDefect Z (2 * n) ≤ 693 / 10 * cubeDefect Z n ^ 2 := by
  have h2 : 3 ≤ 2 * n := by omega
  have h4 : 3 ≤ 2 * (2 * n) := by omega
  set m := 2 * n
  set z := fold Z m m m n
  have z0 : 0 ≤ z := fold_nonneg H h2 h2 h2 hn
  have zD : z ≤ cubeDefect Z n := fold_le_cubeDefect H hn
  have z1 : z ≤ 1 / 70 := zD.trans small
  have zz : z ^ 2 ≤ z / 70 := by nlinarith only [z0, z1]
  have ax1 (b c t : ℕ) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) : Z (2 * m) b c t = 2 * Z m b c t - fold Z t b c m := by
    unfold fold
    rw [(H.axes (2 * m) b c t h4 hb hc ht).1, (H.axes m b c t h2 hb hc ht).1]
    ring
  have ax2 (a c t : ℕ) (ha : 3 ≤ a) (hc : 3 ≤ c) (ht : 3 ≤ t) : Z a (2 * m) c t = 2 * Z a m c t - fold Z a t c m := by
    unfold fold
    rw [(H.axes a (2 * m) c t ha h4 hc ht).2.1, (H.axes a m c t ha h2 hc ht).2.1]
    ring
  have ax3 (a b t : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ht : 3 ≤ t) : Z a b (2 * m) t = 2 * Z a b m t - fold Z a b t m := by
    unfold fold
    rw [(H.axes a b (2 * m) t ha hb h4 ht).2.2, (H.axes a b m t ha hb h2 ht).2.2]
    ring
  have a0 := fold_nonneg H h2 h2 h2 h2
  have b0 := fold_nonneg H h4 h2 h2 h2
  have c0 := fold_nonneg H h4 h4 h2 h2
  have ha : fold Z m m m m ≤ 51 / 100 * z ^ 2 :=
    (fold_double H h2 h2 h2 hn).trans
      (fold_rate (w := 1) z1 (by norm_num) (by norm_num) (by norm_num) z0 (by linarith))
  have ub : fold Z (2 * m) m m n ≤ 2 * z + fold Z m m m m := by
    have e1 := ax1 m m n h2 h2 hn
    have e2 := ax1 m m m h2 h2 h2
    have p := fold_nonneg H hn h2 h2 h2
    change 2 * Z (2 * m) m m n - Z (2 * m) m m m ≤ 2 * (2 * Z m m m n - Z m m m m) + _
    linarith only [e1, e2, p]
  have hb : fold Z (2 * m) m m m ≤ 208 / 100 * z ^ 2 :=
    (fold_double H h4 h2 h2 hn).trans
      (fold_rate (w := 2 + 51 / 7000) z1 (by norm_num) (by norm_num) (by norm_num)
        (fold_nonneg H h4 h2 h2 hn) (by linarith only [ub, ha, zz]))
  have uc : fold Z (2 * m) (2 * m) m n ≤ 4 * z + 2 * fold Z m m m m + fold Z (2 * m) m m m := by
    have e1 := ax2 (2 * m) m n h4 h2 hn
    have e2 := ax2 (2 * m) m m h4 h2 h2
    have p := fold_nonneg H h4 hn h2 h2
    change 2 * Z (2 * m) (2 * m) m n - Z (2 * m) (2 * m) m m ≤ _
    change 2 * Z (2 * m) m m n - Z (2 * m) m m m ≤ _ at ub
    linarith only [e1, e2, p, ub]
  have hc : fold Z (2 * m) (2 * m) m m ≤ 874 / 100 * z ^ 2 :=
    (fold_double H h4 h4 h2 hn).trans
      (fold_rate (w := 4 + 310 / 7000) z1 (by norm_num) (by norm_num) (by norm_num)
        (fold_nonneg H h4 h4 h2 hn) (by linarith only [uc, ha, hb, zz]))
  have ud : fold Z (2 * m) (2 * m) (2 * m) n ≤
      8 * z + 4 * fold Z m m m m + 2 * fold Z (2 * m) m m m + fold Z (2 * m) (2 * m) m m := by
    have e1 := ax3 (2 * m) (2 * m) n h4 h4 hn
    have e2 := ax3 (2 * m) (2 * m) m h4 h4 h2
    have p := fold_nonneg H h4 h4 hn h2
    change 2 * Z (2 * m) (2 * m) (2 * m) n - Z (2 * m) (2 * m) (2 * m) m ≤ _
    change 2 * Z (2 * m) (2 * m) m n - Z (2 * m) (2 * m) m m ≤ _ at uc
    linarith only [e1, e2, p, uc]
  have hd : fold Z (2 * m) (2 * m) (2 * m) m ≤ 3926 / 100 * z ^ 2 :=
    (fold_double H h4 h4 h4 hn).trans
      (fold_rate (w := 8 + 1494 / 7000) z1 (by norm_num) (by norm_num) (by norm_num)
        (fold_nonneg H h4 h4 h4 hn) (by linarith only [ud, ha, hb, hc, zz]))
  rw [cubeDefect_eq H h2]
  linarith only [ha, hb, hc, hd, pow_le_pow_left₀ z0 zD 2, sq_nonneg z]

include H in
theorem cubeDefect_iterate (hn : 3 ≤ n) (small : cubeDefect Z n ≤ 1 / 70) (k : ℕ) :
    cubeDefect Z (2 ^ k * n) ≤ 1 / 70 ∧ 693 / 10 * cubeDefect Z (2 ^ k * n) ≤ (99 / 100) ^ (2 ^ k) := by
  induction k with
  | zero => constructor <;> norm_num <;> linarith only [small]
  | succ k ih =>
    have hm : 3 ≤ 2 ^ k * n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have d0 : 0 ≤ cubeDefect Z (2 ^ k * n) :=
      (fold_nonneg H (by omega) (by omega) (by omega) hm).trans (fold_le_cubeDefect H hm)
    have step := cubeDefect_double H hm ih.1
    rw [show 2 ^ (k + 1) * n = 2 * (2 ^ k * n) by ring]
    constructor
    · nlinarith only [step, ih.1, d0]
    · have := pow_le_pow_left₀ (by positivity) ih.2 2
      rw [← pow_mul, ← pow_succ] at this
      linarith only [this, step]

include H in
theorem defect_le_cubeDefect (hn : 3 ≤ n) : defect Z n ≤ 54 * cubeDefect Z n := by
  have h2 : 3 ≤ 2 * n := by omega
  have h3 : 3 ≤ 3 * n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have grow {X : ℕ → ℕ → ℝ} (h : Slice X) : X (3 * n) n ≤ 3 * X (2 * n) n := by
    have g := h.grow (t := n) (p := 2 * n) (a := 3 * n) hn (by omega) (by omega)
    push_cast at g
    exact le_of_mul_le_mul_left (by linarith only [g]) n0
  have g1 := grow (H.box.first (3 * n) (3 * n) h3 h3)
  have g2 := grow (H.box.second (2 * n) (3 * n) h2 h3)
  have g3 := grow (H.box.third (2 * n) (2 * n) h2 h2)
  have g4 := (thermal_le_fold H h2 h2 h2 hn).trans (fold_le_cubeDefect H hn)
  have g5 := (partition H hn).2
  unfold seed at g5
  linarith only [g1, g2, g3, g4, g5]

include H in
theorem defect_small_of_cube (hn : 3 ≤ n) (small : cubeDefect Z n ≤ 1 / 70) :
    defect Z (1024 * n) ≤ 1 / 1000 := by
  have it := (cubeDefect_iterate H hn small 10).2
  norm_num at it
  have := defect_le_cubeDefect H (n := 1024 * n) (by omega)
  have num : ((99 : ℝ) / 100) ^ 1024 ≤ 1 / 1000 := by
    calc ((99 : ℝ) / 100) ^ 1024 = ((99 / 100) ^ 128) ^ 8 := by rw [← pow_mul]
      _ ≤ (2763 / 10000) ^ 8 := by gcongr; norm_num
      _ ≤ _ := by norm_num
  have bound := it.trans num
  linarith only [bound, this]

def wilsonCubeDefect (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  16 * log (wilsonPartitionRect n n n n β) -
    log (wilsonPartitionRect (2 * n) (2 * n) (2 * n) (2 * n) β)

lemma wilsonCubeDefect_eq (n : ℕ) [NeZero n] (β : ℝ) :
    cubeDefect (wilsonLogRect 1 β) n = wilsonCubeDefect n β := by
  unfold cubeDefect wilsonCubeDefect
  rw [wilsonLogRect_apply (by decide) β, wilsonLogRect_apply (by decide) β]
  simp only [one_mul]

theorem wilson_transferGap_of_cube {n N : ℕ} [NeZero n] {β a_time : ℝ} (hn : 3 ≤ n) (hN : 3072 * n ≤ N)
    (hβ : 0 ≤ β) (ha : 0 < a_time) (small : wilsonCubeDefect n β ≤ 1 / 70) :
    have : NeZero N := ⟨by omega⟩
    TransferGap (wilsonPhysTransfer N N N β) (wilsonPhysVac N N N β)
      (wilsonTopEig N N N β) a_time (log (125 / 98) / ((1024 * n : ℕ) * a_time)) := by
  rw [← wilsonCubeDefect_eq] at small
  exact wilson_transferGap_of_defect (t := 1024 * n) (by omega) (by omega) hβ ha
    (defect_small_of_cube (wilsonTori 1 (by decide) β hβ) hn small)

end Results.YMCubeDoubling
