module

public import SquareGap.Range.AdjacentTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

namespace Results.YMSquareBound.Range
namespace Thermal

variable {Z : Table} (H : Tori Z) {a b c k : ℕ}

lemma fourth_le (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hk : 0 < k)
    {B d : ℝ} (hd : 0 ≤ d) (hu : B ≤ 1 / 8)
    (test : (1 + B / 2 + B ^ 2 / 5) ^ 4 * B ≤ d ^ 3)
    (ht : H.thermal a b c (3*k) ≤ B) :
    H.thermal a b c (4*k) ≤ d * H.thermal a b c (3*k) := by
  let L := 1 + B / 2 + B ^ 2 / 5
  have h3 : 3 ≤ 3*k := by omega
  have h4 : 3 ≤ 4*k := by omega
  have hp := thermal_nonneg H ha hb hc h3
  have hB := hp.trans ht
  have hL : 0 < L := by unfold L; positivity
  have he : exp (H.thermal a b c (3*k)) - 1 ≤ L * H.thermal a b c (3*k) :=
    exp_sub_one_le hp ht hu
  have hs := H.trace a b c (3*k) ha hb hc h3
  have hn (i) := (H.ratios a b c ha hb hc i).1
  have htop (i) : H.r a b c i ^ k ≤ d / L := by
    apply (le_div_iff₀ hL).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hd
    rw [mul_pow, ← pow_mul, Nat.mul_comm]
    have h : H.r a b c i ^ (3*k) ≤ L*B :=
      (hs.summable.le_tsum i (fun j _ => pow_nonneg (hn j) _)).trans
        (hs.tsum_eq.le.trans (he.trans (mul_le_mul_of_nonneg_left ht hL.le)))
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg hL.le 3)).trans
      (by change _ ≤ d ^ 3; convert test using 1; unfold L; ring)
  have hy : exp (H.thermal a b c (4*k)) - 1 ≤
      d / L * (exp (H.thermal a b c (3*k)) - 1) := by
    refine hasSum_le (fun i => ?_) (H.trace a b c (4*k) ha hb hc h4) (hs.mul_left _)
    rw [show 4*k = k + 3*k by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (htop i) (pow_nonneg (hn i) _)
  have hh := hy.trans (mul_le_mul_of_nonneg_left he (div_nonneg hd hL.le))
  rw [← mul_assoc, div_mul_cancel₀ _ hL.ne'] at hh
  linarith only [hh,add_one_le_exp (H.thermal a b c (4*k))]

lemma moment_step (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hk : 0 < k)
    {B d U K : ℝ} (hd : 0 ≤ d) (hd' : 3*d < 4) (hu : B ≤ 1/8)
    (test : (1 + B / 2 + B ^ 2 / 5) ^ 4 * B ≤ d ^ 3)
    (ok : K ≤ (4 - 3*d) * U)
    (h : 4 * H.thermal a b c (3*k) - 3 * H.thermal a b c (4*k) ≤ K)
    (ht : H.thermal a b c (3*k) ≤ B) :
    H.thermal a b c (3*k) ≤ U := by
  have hf := fourth_le H ha hb hc hk hd hu test ht
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hd')).mp
  linarith only [hf,h,ok]

lemma bridge {X : ℕ → ℕ → ℝ} (h : Slice X) (hk : 0 < k) :
    4 * X (6*k) (3*k) - 3 * X (6*k) (4*k) ≤
      6 * X (4*k) (3*k) := by
  obtain ⟨f,hf⟩ := h.exchange
  have h3 : 3 ≤ 3*k := by omega
  have h4 : 3 ≤ 4*k := by omega
  have h6 : 3 ≤ 6*k := by omega
  have a := hf _ _ h4 h3
  have b := hf _ _ h6 h3
  have c := hf _ _ h6 h4
  push_cast at a b c
  linarith only [a,b,c,h.anti _ _ _ h3 h4 (by omega : 4*k ≤ 6*k),h.pos _ _ h3 h4,h.pos _ _ h4 h6]

lemma two_steps (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hk : 0 < k)
    {K d B e U : ℝ} (hd : 0 ≤ d) (hd' : 3*d < 4) (hu : K ≤ 1/8)
    (test : (1 + K / 2 + K ^ 2 / 5) ^ 4 * K ≤ d ^ 3)
    (ok : K ≤ (4 - 3*d) * B)
    (he : 0 ≤ e) (he' : 3*e < 4) (hv : B ≤ 1/8)
    (test' : (1 + B / 2 + B ^ 2 / 5) ^ 4 * B ≤ e ^ 3)
    (ok' : K ≤ (4 - 3*e) * U)
    (h : 4 * H.thermal a b c (3*k) - 3 * H.thermal a b c (4*k) ≤ K) :
    H.thermal a b c (3*k) ≤ U := by
  apply moment_step H ha hb hc hk he he' hv test' ok' h
  apply moment_step H ha hb hc hk hd hd' hu test ok h
  have hh := (H.box.first b c hb hc).anti a (3*k) (4*k) ha (by omega) (by omega)
  linarith only [hh,h]

theorem adjacent_start (hk : 0 < k)
    (hs : 4 * Z (4*k) (4*k) (4*k) (3*k) - 3 * Z (4*k) (4*k) (4*k) (4*k) ≤ 3/250) :
    H.thermal (6*k) (6*k) (6*k) (3*k) ≤ 1/48 := by
  have h4 : 3 ≤ 4*k := by omega
  have h6 : 3 ≤ 6*k := by omega
  have h : 4 * H.thermal (4*k) (4*k) (4*k) (3*k) -
      3 * H.thermal (4*k) (4*k) (4*k) (4*k) ≤ 3/250 := by
    unfold Tori.thermal
    push_cast
    linarith only [hs]
  have h0 : H.thermal (4*k) (4*k) (4*k) (3*k) ≤ 34/10000 := by
    apply two_steps H h4 h4 h4 hk (K := 3/250) (d := 231/1000) (B := 364/100000) (e := 155/1000)
    all_goals first | exact h | norm_num
  have h1 : H.thermal (6*k) (4*k) (4*k) (3*k) ≤ 595/100000 := by
    have p := bridge (H.box.first _ _ h4 h4) hk
    apply two_steps H h6 h4 h4 hk (K := 204/10000) (d := 278/1000) (B := 645/100000) (e := 188/1000)
    all_goals norm_num
    linarith only [p,h0]
  have h2 : H.thermal (6*k) (6*k) (4*k) (3*k) ≤ 108/10000 := by
    have p := bridge (H.box.second _ _ h6 h4) hk
    apply two_steps H h6 h6 h4 hk (K := 357/10000) (d := 338/1000) (B := 12/1000) (e := 231/1000)
    all_goals norm_num
    linarith only [p,h1]
  have p := bridge (H.box.third _ _ h6 h6) hk
  apply two_steps H h6 h6 h6 hk (K := 648/10000) (d := 42/100) (B := 237/10000) (e := 292/1000)
  all_goals norm_num
  linarith only [p,h2]

end Thermal

theorem adjacent_test : AdjacentTest := by
  intro β k _ hβ hs
  have hk := NeZero.pos k
  let Z := wilsonLogRect 1 β
  let H := wilsonTori 1 (by decide) β hβ
  have h : 4 * Z (4*k) (4*k) (4*k) (3*k) - 3 * Z (4*k) (4*k) (4*k) (4*k) ≤ 3/250 := by
    unfold Z
    rw [wilsonLogRect_apply (by decide) β, wilsonLogRect_apply (by decide) β]
    simpa only [adjacentFold, one_mul] using hs
  have ht := Thermal.adjacent_start H hk h
  rw [← shortFold_eq, fold_eq H, show 2 * (3*k) = 6*k by omega]
  have h6 : 3 ≤ 6*k := by omega
  linarith only [ht, thermal_nonneg H h6 h6 h6 h6]

theorem adjacent_gap : AdjacentGap := by
  intro β a k _ hβ ha hs
  have hk := NeZero.pos k
  obtain ⟨m,hm,h⟩ := short_box_gap hβ ha (by omega) (adjacent_test hβ hs)
  exact ⟨m, hm, fun n hn => h n (by omega)⟩

end Results.YMSquareBound.Range
