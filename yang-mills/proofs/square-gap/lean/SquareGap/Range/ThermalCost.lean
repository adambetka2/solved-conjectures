module

public import SquareGap.Range.BoxTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

namespace Results.YMSquareBound.Range
namespace Thermal

def budget : ℝ := 211 / 10000

def expense (x : ℝ) : ℝ := 2 * x - (exp x - 1) ^ 2

lemma expense_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1 / 8) :
    expense x < expense y := by
  have h0 := hx.trans hxy.le
  have h1 : exp y ≤ 5 / 4 := by
    linarith only [exp_sub_one_le h0 hy le_rfl, hy]
  have h2 : exp y - exp x ≤ exp y * (y - x) := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp (x - y)) (exp_pos y).le
    rw [add_mul, ← exp_add, sub_add_cancel] at this
    linarith only [this]
  have h3 := exp_monotone hxy.le
  have h4 : (exp y - 1) ^ 2 - (exp x - 1) ^ 2 ≤ 5 / 8 * (y - x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 5 / 2 - exp y - exp x by linarith),
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hxy.le), h2]
  unfold expense
  linarith only [h4, hxy]

lemma expense_le {Z : Table} (H : Tori Z) {a b c t : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (ht : 3 ≤ t) : expense (H.thermal a b c t) ≤ fold Z a b c t := by
  rw [fold_eq H]
  unfold expense
  linarith only [thermal_square H ha hb hc ht, add_one_le_exp (H.thermal a b c (2 * t))]

lemma small_start {Z : Table} (H : Tori Z) {a b c t : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (ht : 3 ≤ t) (h : fold Z a b c t ≤ 1 / 24) : H.thermal a b c t ≤ budget := by
  have h0 : 0 ≤ budget := by norm_num [budget]
  have h1 : 1 / 24 ≤ expense budget := by
    have p := exp_sub_one_le h0 le_rfl (show budget ≤ 1 / 8 by norm_num [budget])
    unfold expense
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp h0)) p 2
    unfold budget at *
    linarith only [sq]
  by_contra! h2
  exact (expense_mono h0 h2 ((thermal_le_fold H ha hb hc ht).trans (h.trans (by norm_num)))).not_ge
    ((expense_le H ha hb hc ht).trans (h.trans h1))

lemma stretch_cost {x y d k U : ℝ} (hx : 0 ≤ x) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hxU : k * (d * x) ≤ U) (hu : U ≤ 1 / 16)
    (ck : (1 + U / 2 + U ^ 2 / 5) ^ 2 * U * k ≤ 2 * (k - 1))
    (h : expense y ≤ 2 * (d * x)) (h' : y ≤ 2 * (d * x)) :
    y ≤ k * (d * x) := by
  have hx0 := mul_nonneg (show 0 ≤ d by linarith) hx
  have hk0 := mul_nonneg (show 0 ≤ k by linarith) hx0
  have h2 : y ≤ 1 / 8 := by linarith only [h', hxU, hu, mul_le_mul_of_nonneg_right hk hx0]
  have p := exp_sub_one_le hk0 hxU (by linarith only [hu])
  have s := pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hk0)) p 2
  have hh : 2 * (d * x) ≤ expense (k * (d * x)) := by
    unfold expense
    nlinarith only [s, mul_le_mul_of_nonneg_right ck hx0,
      mul_le_mul_of_nonneg_left hxU (mul_nonneg (sq_nonneg (1 + U / 2 + U ^ 2 / 5)) hk0)]
  by_contra! b
  exact (expense_mono hk0 b h2).not_ge (h.trans hh)

lemma stretch {X : ℕ → ℕ → ℝ} (h : Slice X) {t n : ℕ} (ht : 3 ≤ t) (hn : 2 * t ≤ n)
    {d : ℝ} (hd : 1 ≤ d) (he : (n : ℝ) = d * (2 * t : ℕ)) :
    2 * X n t - X n (2 * t) ≤ 2 * (d * X (2 * t) t) := by
  obtain ⟨c, hc⟩ := h.exchange
  have hm : 3 ≤ 2 * t := by omega
  have h3 := hm.trans hn
  have h1 := hc n t h3 ht
  have h2 := hc n (2 * t) h3 hm
  have h4 := congrArg (fun z => d * z) (hc (2 * t) t hm ht)
  rw [he] at h1 h2
  push_cast at h1 h2 h4
  linarith only [h1, h2, h4, h.anti t _ n ht hm hn, h.pos (2 * t) n hm h3,
    mul_le_mul_of_nonneg_right hd (h.pos t (2 * t) ht hm)]

variable {Z : Table} (H : Tori Z) {t n : ℕ} {d : ℝ}

lemma stretch_le {X : ℕ → ℕ → ℝ} (h : Slice X)
    (ht : 3 ≤ t) (hn : 2 * t ≤ n) (hd : 1 ≤ d) (he : (n : ℝ) = d * (2 * t : ℕ))
    (sq : exp (X n (2 * t)) - 1 ≤ (exp (X n t) - 1) ^ 2)
    {k U : ℝ} (hk : 1 ≤ k) (hxU : k * (d * X (2 * t) t) ≤ U) (hu : U ≤ 1 / 16)
    (ck : (1 + U / 2 + U ^ 2 / 5) ^ 2 * U * k ≤ 2 * (k - 1)) :
    X n t ≤ k * (d * X (2 * t) t) := by
  have hst := stretch h ht hn hd he
  refine stretch_cost (h.pos _ _ (by omega) ht) hd hk hxU hu ck ?_ ?_
  · unfold expense
    linarith only [add_one_le_exp (X n (2 * t)), sq, hst]
  · linarith only [hst, h.anti n t (2 * t) (by omega) ht (by omega)]

lemma space_growth (ht : 3 ≤ t) (hn : 2 * t ≤ n) (hd : 1 ≤ d) (hu : d ≤ 4 / 3)
    (he : (n : ℝ) = d * (2 * t : ℕ)) (hs : H.thermal (2 * t) (2 * t) (2 * t) t ≤ budget) :
    exp (H.thermal n n n t) - 1 ≤ 1096 / 1000 * d ^ 3 * H.thermal (2 * t) (2 * t) (2 * t) t := by
  have hm : 3 ≤ 2 * t := by omega
  have h3 := hm.trans hn
  have d0 : 0 ≤ d := by linarith
  have a0 := thermal_nonneg H hm hm hm ht
  have b0 := thermal_nonneg H h3 hm hm ht
  have c0 := thermal_nonneg H h3 h3 hm ht
  have e0 := thermal_nonneg H h3 h3 h3 ht
  have b1 := stretch_le (H.box.first _ _ hm hm) ht hn hd he (thermal_square H h3 hm hm ht)
    (k := 1015 / 1000) (U := 2856 / 100000) (by norm_num)
    (by unfold budget at hs
        linarith only [mul_le_mul hu hs a0 (by norm_num)]) (by norm_num) (by norm_num)
  have b2 : H.thermal n (2 * t) (2 * t) t ≤ 2856 / 100000 := by
    unfold budget at hs
    linarith only [b1, mul_le_mul hu hs a0 (by norm_num)]
  have c1 := stretch_le (H.box.second _ _ h3 hm) ht hn hd he (thermal_square H h3 h3 hm ht)
    (k := 1021 / 1000) (U := 389 / 10000) (by norm_num)
    (by linarith only [mul_le_mul hu b2 b0 (by norm_num)]) (by norm_num) (by norm_num)
  have c2 : H.thermal n n (2 * t) t ≤ 389 / 10000 := by
    linarith only [c1, mul_le_mul hu b2 b0 (by norm_num)]
  have e1 := stretch_le (H.box.third _ _ h3 h3) ht hn hd he (thermal_square H h3 h3 h3 ht)
    (k := 1029 / 1000) (U := 534 / 10000) (by norm_num)
    (by linarith only [mul_le_mul hu c2 c0 (by norm_num)]) (by norm_num) (by norm_num)
  have e2 : H.thermal n n n t ≤ 534 / 10000 := by
    linarith only [e1, mul_le_mul hu c2 c0 (by norm_num)]
  refine (exp_sub_one_le e0 e2 (by norm_num)).trans ?_
  linarith only [e1, mul_le_mul_of_nonneg_left c1 d0, mul_le_mul_of_nonneg_left b1 (sq_nonneg d),
    mul_nonneg (pow_nonneg d0 3) a0]

end Thermal
end Results.YMSquareBound.Range
