module

public import PearceyString.HardyReduction
public import PearceyString.PearceyAsymptotics
public import PearceyString.WronskianZeroFree

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace PearceyString

theorem pearceyTau_ne_zero_upperHalfPlane (T : ℝ) {Z : ℂ} (hZ : 0 ≤ Z.im) :
    pearceyTau (T : ℂ) Z ≠ 0 := by
  refine ne_zero_of_im_nonneg (differentiable_pearceyTau (T : ℂ)) (pearceyTau_ode (T : ℂ))
    (fun Y _ => ?_) (fun Y _ => ?_) (fun Y _ => ?_) (pearceyTau_exists_ne_zero T) hZ
  · simpa [pearceyTau] using pearceyMoment_tendsto_zero_right 0 T Y
  · simpa [deriv_pearceyTau] using pearceyMoment_tendsto_zero_right 1 T Y
  · simpa [deriv2_pearceyTau] using pearceyMoment_tendsto_zero_right 2 T Y

theorem pearceyTau_ne_zero_real (T X : ℝ) : pearceyTau (T : ℂ) (X : ℂ) ≠ 0 :=
  pearceyTau_ne_zero_upperHalfPlane T (by simp)

lemma pearceyU_eq_re_pearceyLambda (T X : ℝ) :
    pearceyU T X = (pearceyLambda (T : ℂ) (X : ℂ)).re := by
  unfold pearceyU pearceyLambda
  simp [mul_re]

private lemma differentiableOn_pearceyLambda (T : ℝ) :
    DifferentiableOn ℂ (pearceyLambda (T : ℂ)) {z : ℂ | pearceyTau (T : ℂ) z ≠ 0} := by
  have h1 : Differentiable ℂ (deriv (pearceyTau (T : ℂ))) := by
    have heq : deriv (pearceyTau (T : ℂ)) = fun z => pearceyMoment 1 0 (T : ℂ) z :=
      funext (deriv_pearceyTau (T : ℂ))
    rw [heq]
    exact differentiable_pearceyMoment_Z 1 0 (T : ℂ)
  unfold pearceyLambda
  refine DifferentiableOn.const_mul ?_ (2 * I)
  exact h1.differentiableOn.div (differentiable_pearceyTau (T : ℂ)).differentiableOn
    fun z hz => hz

private lemma pearceyLambda_deriv_formulas (T : ℝ) {Z : ℂ} (htau : pearceyTau (T : ℂ) Z ≠ 0) :
    deriv (pearceyLambda (T : ℂ)) Z =
      2 * I * (deriv (deriv (pearceyTau (T : ℂ))) Z / pearceyTau (T : ℂ) Z -
        (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) ^ 2) ∧
    deriv (deriv (pearceyLambda (T : ℂ))) Z =
      2 * I * (deriv (deriv (deriv (pearceyTau (T : ℂ)))) Z / pearceyTau (T : ℂ) Z -
        3 * (deriv (deriv (pearceyTau (T : ℂ))) Z / pearceyTau (T : ℂ) Z) *
          (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) +
        2 * (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) ^ 3) := by
  have ht0 : ∀ z, HasDerivAt (pearceyTau (T : ℂ)) (deriv (pearceyTau (T : ℂ)) z) z := fun z =>
    (differentiable_pearceyTau (T : ℂ) z).hasDerivAt
  have ht1 : ∀ z, HasDerivAt (deriv (pearceyTau (T : ℂ)))
      (deriv (deriv (pearceyTau (T : ℂ))) z) z := fun z => by
    have heq : deriv (pearceyTau (T : ℂ)) = fun w => pearceyMoment 1 0 (T : ℂ) w :=
      funext (deriv_pearceyTau (T : ℂ))
    rw [heq]
    simpa [deriv2_pearceyTau, deriv_pearceyMoment_Z] using
      hasDerivAt_pearceyMoment_Z 1 0 (T : ℂ) z
  have ht2 : ∀ z, HasDerivAt (deriv (deriv (pearceyTau (T : ℂ))))
      (deriv (deriv (deriv (pearceyTau (T : ℂ)))) z) z := fun z => by
    have heq : deriv (deriv (pearceyTau (T : ℂ))) = fun w => pearceyMoment 2 0 (T : ℂ) w :=
      funext (deriv2_pearceyTau (T : ℂ))
    rw [heq]
    simpa [deriv3_pearceyTau, deriv_pearceyMoment_Z] using
      hasDerivAt_pearceyMoment_Z 2 0 (T : ℂ) z
  have h1 : ∀ z, pearceyTau (T : ℂ) z ≠ 0 →
      deriv (pearceyLambda (T : ℂ)) z =
        2 * I * (deriv (deriv (pearceyTau (T : ℂ))) z / pearceyTau (T : ℂ) z -
          (deriv (pearceyTau (T : ℂ)) z / pearceyTau (T : ℂ) z) ^ 2) := by
    intro z hz
    have hdiv := ((ht1 z).fun_div (ht0 z) hz).const_mul (2 * I)
    have hderiv := hdiv.deriv
    unfold pearceyLambda
    rw [hderiv]
    field_simp [hz]
  refine ⟨h1 Z htau, ?_⟩
  have hopen : IsOpen {z : ℂ | pearceyTau (T : ℂ) z ≠ 0} :=
    isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
  have hev : deriv (pearceyLambda (T : ℂ)) =ᶠ[𝓝 Z]
      fun z => 2 * I * (deriv (deriv (pearceyTau (T : ℂ))) z / pearceyTau (T : ℂ) z -
        (deriv (pearceyTau (T : ℂ)) z / pearceyTau (T : ℂ) z) ^ 2) := by
    filter_upwards [hopen.mem_nhds htau] with z hz
    exact h1 z hz
  have hd_a := (ht1 Z).fun_div (ht0 Z) htau
  have hd_b := (ht2 Z).fun_div (ht0 Z) htau
  have hd_a2 : HasDerivAt (fun z => (deriv (pearceyTau (T : ℂ)) z / pearceyTau (T : ℂ) z) ^ 2)
      (2 * (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) *
        ((deriv (deriv (pearceyTau (T : ℂ))) Z * pearceyTau (T : ℂ) Z -
          deriv (pearceyTau (T : ℂ)) Z * deriv (pearceyTau (T : ℂ)) Z) / pearceyTau (T : ℂ) Z ^ 2)) Z := by
    have hmul := hd_a.fun_mul hd_a
    convert hmul using 1
    · ext z; ring
    · ring
  have hd_rhs := (hd_b.fun_sub hd_a2).const_mul (2 * I)
  have hmain : HasDerivAt (deriv (pearceyLambda (T : ℂ)))
      (2 * I * (deriv (deriv (deriv (pearceyTau (T : ℂ)))) Z / pearceyTau (T : ℂ) Z -
        3 * (deriv (deriv (pearceyTau (T : ℂ))) Z / pearceyTau (T : ℂ) Z) *
          (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) +
        2 * (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) ^ 3)) Z := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert hd_rhs using 1
    field_simp [htau]
    ring
  exact hmain.deriv

lemma pearceyLambda_complex_ode (T : ℝ) {Z : ℂ} (htau : pearceyTau (T : ℂ) Z ≠ 0) :
    Z + (T : ℂ) * pearceyLambda (T : ℂ) Z - (1 / 2 : ℂ) * pearceyLambda (T : ℂ) Z ^ 3 -
      3 * I * pearceyLambda (T : ℂ) Z * deriv (pearceyLambda (T : ℂ)) Z +
      2 * deriv (deriv (pearceyLambda (T : ℂ))) Z = 0 := by
  obtain ⟨hL1, hL2⟩ := pearceyLambda_deriv_formulas T htau
  have hode := pearceyTau_ode (T : ℂ) Z
  have hcalc : Z + (T : ℂ) * pearceyLambda (T : ℂ) Z - (1 / 2 : ℂ) * pearceyLambda (T : ℂ) Z ^ 3 -
      3 * I * pearceyLambda (T : ℂ) Z * deriv (pearceyLambda (T : ℂ)) Z +
      2 * deriv (deriv (pearceyLambda (T : ℂ))) Z =
      (I / pearceyTau (T : ℂ) Z) *
        (4 * deriv (deriv (deriv (pearceyTau (T : ℂ)))) Z +
          2 * (T : ℂ) * deriv (pearceyTau (T : ℂ)) Z - I * Z * pearceyTau (T : ℂ) Z) := by
    rw [hL1, hL2]
    unfold pearceyLambda
    field_simp [htau]
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    ring_nf
    simp only [hI2, hI3]
    ring
  rw [hcalc, hode, mul_zero]

lemma pearceyUV_wronskian_identity (T X : ℝ) :
    3 * (pearceyLambda (T : ℂ) (X : ℂ)).re ^ 2 - (pearceyLambda (T : ℂ) (X : ℂ)).im ^ 2 -
      4 * deriv (fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).im) X - 2 * T = 0 := by
  have hW0 : wronskianForm (pearceyTau (T : ℂ)) T (X : ℂ) = 0 :=
    wronskianForm_real_eq_zero (differentiable_pearceyTau (T : ℂ)) (pearceyTau_ode (T : ℂ))
      (by simpa [pearceyTau] using pearceyMoment_tendsto_zero_right 0 T 0)
      (by simpa [deriv_pearceyTau] using pearceyMoment_tendsto_zero_right 1 T 0)
      (by simpa [deriv2_pearceyTau] using pearceyMoment_tendsto_zero_right 2 T 0) X
  have hopen : IsOpen {z : ℂ | pearceyTau (T : ℂ) z ≠ 0} :=
    isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
  have htau : pearceyTau (T : ℂ) (X : ℂ) ≠ 0 := pearceyTau_ne_zero_real T X
  have hVd : deriv (fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).im) X =
      (deriv (pearceyLambda (T : ℂ)) (X : ℂ)).im :=
    (hasDerivAt_im_of_holomorphic hopen (differentiableOn_pearceyLambda T) htau).deriv
  obtain ⟨hL1, _⟩ := pearceyLambda_deriv_formulas T htau
  rw [hVd, hL1]
  set t0 : ℂ := pearceyTau (T : ℂ) (X : ℂ)
  set t1 : ℂ := deriv (pearceyTau (T : ℂ)) (X : ℂ)
  set t2 : ℂ := deriv (deriv (pearceyTau (T : ℂ))) (X : ℂ)
  set a : ℂ := t1 / t0
  set b : ℂ := t2 / t0
  have hLam : pearceyLambda (T : ℂ) (X : ℂ) = 2 * I * a := rfl
  have hre : (pearceyLambda (T : ℂ) (X : ℂ)).re = -2 * a.im := by
    rw [hLam]; simp [mul_re]
  have him : (pearceyLambda (T : ℂ) (X : ℂ)).im = 2 * a.re := by
    rw [hLam]; simp [mul_im]
  have hdim : (2 * I * (b - a ^ 2)).im = 2 * (b.re - (a.re ^ 2 - a.im ^ 2)) := by
    simp [mul_im, sq, mul_re]
  rw [hre, him, hdim]
  have hnorm_pos : 0 < ‖t0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr htau)
  have hW_div : 2 * (a.re ^ 2 + a.im ^ 2) - 4 * b.re - T = 0 := by
    have ha_norm : a.re ^ 2 + a.im ^ 2 = ‖t1‖ ^ 2 / ‖t0‖ ^ 2 := by
      have : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [this, show ‖a‖ = ‖t1‖ / ‖t0‖ from norm_div t1 t0, div_pow]
    have hb_re : b.re = (t2 * starRingEnd ℂ t0).re / ‖t0‖ ^ 2 := by
      have hconj : b = t2 * starRingEnd ℂ t0 / ((‖t0‖ ^ 2 : ℝ) : ℂ) := by
        simp only [b]
        have hmul : t0 * starRingEnd ℂ t0 = ((‖t0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.sq_norm]
        have hne : ((‖t0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        field_simp [htau, hne]
        rw [← hmul]
        ring
      rw [hconj, div_ofReal_re]
    rw [ha_norm, hb_re]
    have hW_eq : 2 * ‖t1‖ ^ 2 - 4 * (t2 * starRingEnd ℂ t0).re - T * ‖t0‖ ^ 2 = 0 := hW0
    field_simp [hnorm_pos.ne']
    linarith
  linarith

private lemma tail_integrable_of_rpow_decay {g : ℝ → ℂ} {x R₀ C p : ℝ}
    (hp : p < -1) (hR₀ : 1 ≤ R₀) (hC : 0 ≤ C)
    (hg_cont : Continuous g)
    (hg_bound : ∀ y : ℝ, R₀ ≤ |y| → ‖g y‖ ≤ C * |y| ^ (p + 1)) :
    ∀ ε > 0, IntegrableOn (fun y : ℝ => g y / ((y : ℂ) - (x : ℂ))) {y : ℝ | ε ≤ |y - x|} := by
  intro ε hε
  set M : ℝ := max (max (2 * R₀) (2 * |x| + 1)) (ε + 1)
  have hM_ge_eps : ε < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hM_pos : 0 < M := lt_trans hε hM_ge_eps
  have hset_eq : {y : ℝ | ε ≤ |y - x|} =
      (Iic (x - M) ∪ Icc (x - M) (x - ε)) ∪ (Icc (x + ε) (x + M) ∪ Ici (x + M)) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Icc, mem_Ici, le_abs]
    constructor
    · intro h
      rcases h with h | h
      · right
        rcases le_or_gt y (x + M) with h1 | h1
        · left; exact ⟨by linarith, h1⟩
        · right; linarith
      · left
        rcases le_or_gt y (x - M) with h1 | h1
        · left; exact h1
        · right; exact ⟨h1.le, by linarith⟩
    · intro h
      rcases h with (h | h) | (h | h)
      · right; linarith
      · right; linarith [h.2]
      · left; linarith [h.1]
      · left; linarith
  rw [hset_eq]
  have hcont_on : ∀ a b : ℝ, (∀ y ∈ Icc a b, y ≠ x) →
      IntegrableOn (fun y : ℝ => g y / ((y : ℂ) - (x : ℂ))) (Icc a b) := by
    intro a b hne
    refine ContinuousOn.integrableOn_Icc ?_
    refine hg_cont.continuousOn.div (by fun_prop) fun y hy => ?_
    intro h0
    have : y - x = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    exact hne y hy (by linarith)
  have hint_c1 : IntegrableOn (fun y : ℝ => g y / ((y : ℂ) - (x : ℂ))) (Icc (x - M) (x - ε)) :=
    hcont_on _ _ fun y hy => by linarith [hy.2]
  have hint_c2 : IntegrableOn (fun y : ℝ => g y / ((y : ℂ) - (x : ℂ))) (Icc (x + ε) (x + M)) :=
    hcont_on _ _ fun y hy => by linarith [hy.1]
  have hbound_far : ∀ y : ℝ, M ≤ |y - x| →
      ‖g y / ((y : ℂ) - (x : ℂ))‖ ≤ (C * 2 ^ (|p + 1|)) * |y - x| ^ p := by
    intro y hy
    have hM1 : 2 * |x| + 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hMR : 2 * R₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hy_ge_half : |y - x| / 2 ≤ |y| := by
      have h1 : |y - x| ≤ |y| + |x| := by
        simpa [sub_eq_add_neg] using abs_add_le y (-x)
      linarith
    have hy_le_two : |y| ≤ 2 * |y - x| := by
      have h1 : |y| ≤ |y - x| + |x| := by
        simpa using abs_add_le (y - x) x
      linarith
    have hy_R0 : R₀ ≤ |y| := by linarith
    have hgy := hg_bound y hy_R0
    have hyx_pos : 0 < |y - x| := lt_of_lt_of_le hM_pos hy
    have hy_pos : 0 < |y| := lt_of_lt_of_le (by linarith) hy_R0
    have hrpow_cmp : |y| ^ (p + 1) ≤ 2 ^ (|p + 1|) * |y - x| ^ (p + 1) := by
      rcases le_or_gt (p + 1) 0 with hneg | hpos
      · rw [abs_of_nonpos hneg]
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge_half hneg
        rw [Real.div_rpow hyx_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), mul_comm] at h1
        exact h1
      · rw [abs_of_pos hpos]
        have h1 := Real.rpow_le_rpow hy_pos.le hy_le_two hpos.le
        rw [Real.mul_rpow (by norm_num) hyx_pos.le] at h1
        exact h1
    rw [norm_div]
    have hden : ‖(y : ℂ) - (x : ℂ)‖ = |y - x| := by
      have : (y : ℂ) - (x : ℂ) = ((y - x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hden]
    calc
      ‖g y‖ / |y - x| ≤ (C * |y| ^ (p + 1)) / |y - x| :=
        div_le_div_of_nonneg_right hgy hyx_pos.le
      _ ≤ (C * (2 ^ |p + 1| * |y - x| ^ (p + 1))) / |y - x| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_cmp hC) hyx_pos.le
      _ = C * 2 ^ |p + 1| * (|y - x| ^ (p + 1) / |y - x|) := by ring
      _ = C * 2 ^ |p + 1| * |y - x| ^ p := by
        congr 1
        rw [Real.rpow_add hyx_pos, Real.rpow_one, mul_div_cancel_right₀ _ hyx_pos.ne']
  have hdom_pos : IntegrableOn (fun y : ℝ => (C * 2 ^ |p + 1|) * |y - x| ^ p) (Ici (x + M)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h1 : IntegrableOn (fun t : ℝ => t ^ p) (Ioi M) := integrableOn_Ioi_rpow_of_lt hp hM_pos
    have hm : MeasurableEmbedding (fun t : ℝ => x + t) := (Homeomorph.addLeft x).measurableEmbedding
    have hpre : (fun t : ℝ => x + t) ⁻¹' Ioi (x + M) = Ioi M := by
      ext t
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    have h2 : IntegrableOn (fun t : ℝ => (t - x) ^ p) (Ioi (x + M)) := by
      have hmap := (hm.integrableOn_map_iff (f := fun t : ℝ => (t - x) ^ p)
        (μ := volume) (s := Ioi (x + M))).mpr (by rw [hpre]; simpa [Function.comp_def] using h1)
      rw [(measurePreserving_add_left (volume : Measure ℝ) x).map_eq] at hmap
      exact hmap
    have h2' : IntegrableOn (fun y : ℝ => (C * 2 ^ |p + 1|) * (y - x) ^ p) (Ioi (x + M)) :=
      h2.const_mul (C * 2 ^ |p + 1|)
    refine h2'.congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos (by linarith [hy.out] : 0 < y - x)]
  have hdom_neg : IntegrableOn (fun y : ℝ => (C * 2 ^ |p + 1|) * |y - x| ^ p) (Iic (x - M)) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ p) (Ioi M) := integrableOn_Ioi_rpow_of_lt hp hM_pos
    have hm : MeasurableEmbedding (fun t : ℝ => x - t) :=
      ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft x)).measurableEmbedding
    have hpre : (fun t : ℝ => x - t) ⁻¹' Iio (x - M) = Ioi M := by
      ext t
      simp only [mem_preimage, mem_Iio, mem_Ioi]
      constructor <;> intro h <;> linarith
    have hmap_eq : Measure.map (fun t : ℝ => x - t) (volume : Measure ℝ) = volume := by
      have hcomp : (fun t : ℝ => x - t) = (fun t : ℝ => x + t) ∘ (fun t : ℝ => -t) := by
        ext t
        simp [sub_eq_add_neg]
      rw [hcomp, ← Measure.map_map (measurable_const_add x) measurable_neg,
        Measure.map_neg_eq_self, (measurePreserving_add_left (volume : Measure ℝ) x).map_eq]
    have h2 : IntegrableOn (fun t : ℝ => (x - t) ^ p) (Iio (x - M)) := by
      have hmap := (hm.integrableOn_map_iff (f := fun t : ℝ => (x - t) ^ p)
        (μ := volume) (s := Iio (x - M))).mpr (by rw [hpre]; simpa [Function.comp_def] using h1)
      rw [hmap_eq] at hmap
      exact hmap
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h2' : IntegrableOn (fun y : ℝ => (C * 2 ^ |p + 1|) * (x - y) ^ p) (Iio (x - M)) :=
      h2.const_mul (C * 2 ^ |p + 1|)
    refine h2'.congr_fun (fun y hy => ?_) measurableSet_Iio
    rw [abs_of_neg (by linarith [hy.out] : y - x < 0), neg_sub]
  have hint_pos : IntegrableOn (fun y : ℝ => g y / ((y : ℂ) - (x : ℂ))) (Ici (x + M)) := by
    refine hdom_pos.mono' ?_ ?_
    · refine (hg_cont.continuousOn.div (by fun_prop) fun y hy => ?_).aestronglyMeasurable measurableSet_Ici
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, ofReal_re, zero_re] at this
      linarith [hy.out]
    · filter_upwards [self_mem_ae_restrict measurableSet_Ici] with y hy
      exact hbound_far y (by rw [abs_of_pos (by linarith [hy.out])]; linarith [hy.out])
  have hint_neg : IntegrableOn (fun y : ℝ => g y / ((y : ℂ) - (x : ℂ))) (Iic (x - M)) := by
    refine hdom_neg.mono' ?_ ?_
    · refine (hg_cont.continuousOn.div (by fun_prop) fun y hy => ?_).aestronglyMeasurable measurableSet_Iic
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, ofReal_re, zero_re] at this
      linarith [hy.out]
    · filter_upwards [self_mem_ae_restrict measurableSet_Iic] with y hy
      exact hbound_far y (by rw [abs_of_neg (by linarith [hy.out]), neg_sub]; linarith [hy.out])
  exact (hint_neg.union hint_c1).union (hint_c2.union hint_pos)

theorem pearcey_benjamin_ono_string_equation (T X : ℝ) :
    (∀ ε > 0, IntegrableOn (fun y : ℝ => deriv (pearceyU T) y / (y - X)) {y : ℝ | ε ≤ |y - X|}) ∧
    (∀ ε > 0, IntegrableOn (fun y : ℝ => deriv (fun t => pearceyU T t ^ 2) y / (y - X))
      {y : ℝ | ε ≤ |y - X|}) ∧
    HasNonlocalD (pearceyU T) X (deriv (pearceyV T) X) ∧
    HasNonlocalD (fun y => pearceyU T y ^ 2) X
      (-deriv (fun y => pearceyU T y * pearceyV T y) X - 2 * deriv (deriv (pearceyU T)) X) ∧
    X - 2 * pearceyU T X * T + 4 * pearceyU T X ^ 3 -
      6 * pearceyU T X * nonlocalD (pearceyU T) X -
      3 * nonlocalD (fun y => pearceyU T y ^ 2) X -
      4 * deriv (deriv (pearceyU T)) X = 0 := by
  set Ω : Set ℂ := {z : ℂ | pearceyTau (T : ℂ) z ≠ 0}
  have hΩ : IsOpen Ω := isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
  have hsub : {z : ℂ | 0 ≤ z.im} ⊆ Ω := fun z hz => pearceyTau_ne_zero_upperHalfPlane T hz
  have hΛ : DifferentiableOn ℂ (pearceyLambda (T : ℂ)) Ω := differentiableOn_pearceyLambda T
  have hΛd : DifferentiableOn ℂ (deriv (pearceyLambda (T : ℂ))) Ω := hΛ.deriv hΩ
  have hΛdd : DifferentiableOn ℂ (deriv (deriv (pearceyLambda (T : ℂ)))) Ω := hΛd.deriv hΩ
  have hΛ2 : DifferentiableOn ℂ (fun z => pearceyLambda (T : ℂ) z ^ 2) Ω := by
    convert hΛ.mul hΛ using 1
    ext z
    simp [Pi.mul_apply, sq]
  obtain ⟨R₀, C, hR₀1, hCnn, hbounds⟩ := pearceyLambda_bounds_upperHalfPlane T
  have hderiv_sq : ∀ z ∈ Ω, deriv (fun w => pearceyLambda (T : ℂ) w ^ 2) z =
      2 * pearceyLambda (T : ℂ) z * deriv (pearceyLambda (T : ℂ)) z := by
    intro z hz
    have hd : HasDerivAt (pearceyLambda (T : ℂ)) (deriv (pearceyLambda (T : ℂ)) z) z :=
      (hΛ.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
    have hmul : HasDerivAt (fun w => pearceyLambda (T : ℂ) w ^ 2)
        (2 * pearceyLambda (T : ℂ) z * deriv (pearceyLambda (T : ℂ)) z) z := by
      convert hd.fun_mul hd using 1
      · ext w; ring
      · ring
    exact hmul.deriv
  have hdecay_gen : ∀ {f : ℂ → ℂ} {D q : ℝ}, 0 ≤ D → q < 0 →
      (∀ Z : ℂ, 0 ≤ Z.im → R₀ ≤ ‖Z‖ → ‖f Z‖ ≤ D * ‖Z‖ ^ q) →
      ∀ x : ℝ, ∀ η > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
        ‖f ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η := by
    intro f D q hD hq hf x η hη
    have htend : Tendsto (fun t : ℝ => D * t ^ q) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -q)).const_mul D
    have hev := htend.eventually (Iio_mem_nhds hη)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    refine ⟨max (R₀ + |x|) (M₀ + |x| + 1), fun R hR θ hθ => ?_⟩
    set Z : ℂ := (x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)
    have hRpos : 0 < R := by linarith [le_max_left (R₀ + |x|) (M₀ + |x| + 1), abs_nonneg x]
    have hZim : 0 ≤ Z.im := by
      simp only [Z, add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul, add_zero, exp_ofReal_mul_I_im]
      exact mul_nonneg hRpos.le (Real.sin_nonneg_of_mem_Icc hθ)
    have hZnorm : R - |x| ≤ ‖Z‖ := by
      have h1 := norm_sub_norm_le ((R : ℂ) * exp ((θ : ℂ) * I)) (-(x : ℂ))
      have h2 : ‖(R : ℂ) * exp ((θ : ℂ) * I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h3 : ‖-(x : ℂ)‖ = |x| := by simp [Complex.norm_real, Real.norm_eq_abs]
      have h4 : (R : ℂ) * exp ((θ : ℂ) * I) - -(x : ℂ) = Z := by simp [Z]; ring
      rw [h2, h3, h4] at h1
      exact h1
    have hZR0 : R₀ ≤ ‖Z‖ := by linarith [le_max_left (R₀ + |x|) (M₀ + |x| + 1)]
    have hZM0 : M₀ ≤ ‖Z‖ := by linarith [le_max_right (R₀ + |x|) (M₀ + |x| + 1)]
    exact le_trans (hf Z hZim hZR0) (hM₀ ‖Z‖ hZM0).le
  have hdecay1 := hdecay_gen hCnn (by norm_num : -(2 / 3 : ℝ) < 0)
    (fun Z hZ hZR => (hbounds Z hZ hZR).2.2.1)
  have hdecay2 : ∀ x : ℝ, ∀ η > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖deriv (fun z => pearceyLambda (T : ℂ) z ^ 2) ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η := by
    refine hdecay_gen (show 0 ≤ 2 * C ^ 2 by positivity) (by norm_num : -(1 / 3 : ℝ) < 0)
      fun Z hZ hZR => ?_
    rw [hderiv_sq Z (hsub hZ), norm_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    obtain ⟨_, hb0, hb1, _⟩ := hbounds Z hZ hZR
    have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le (by norm_num) (le_trans hR₀1 hZR)
    calc
      2 * ‖pearceyLambda (T : ℂ) Z‖ * ‖deriv (pearceyLambda (T : ℂ)) Z‖
        ≤ 2 * (C * ‖Z‖ ^ (1 / 3 : ℝ)) * (C * ‖Z‖ ^ (-(2 / 3 : ℝ))) := by gcongr
      _ = 2 * C ^ 2 * (‖Z‖ ^ (1 / 3 : ℝ) * ‖Z‖ ^ (-(2 / 3 : ℝ))) := by ring
      _ = 2 * C ^ 2 * ‖Z‖ ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hZpos]; norm_num
  have hdecay3 := hdecay_gen hCnn (by norm_num : (-1 : ℝ) < 0)
    (fun Z hZ hZR => (hbounds Z hZ hZR).2.2.2)
  have hint1 : ∀ x : ℝ, ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (pearceyLambda (T : ℂ)) (y : ℂ) / ((y : ℂ) - (x : ℂ)))
      {y : ℝ | ε ≤ |y - x|} := fun x =>
    tail_integrable_of_rpow_decay (p := -(5 / 3 : ℝ)) (by norm_num) hR₀1 hCnn
      (hΛd.continuousOn.comp_continuous Complex.continuous_ofReal fun y => hsub (by simp))
      (fun y hy => by
        have hb := (hbounds (y : ℂ) (by simp) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hy)).2.2.1
        rw [show -(5 / 3 : ℝ) + 1 = -(2 / 3 : ℝ) by norm_num]
        simpa [Complex.norm_real, Real.norm_eq_abs] using hb)
  have hint2 : ∀ x : ℝ, ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (fun z => pearceyLambda (T : ℂ) z ^ 2) (y : ℂ) / ((y : ℂ) - (x : ℂ)))
      {y : ℝ | ε ≤ |y - x|} := fun x =>
    tail_integrable_of_rpow_decay (p := -(4 / 3 : ℝ)) (by norm_num) hR₀1 (by positivity : 0 ≤ 2 * C ^ 2)
      ((hΛ2.deriv hΩ).continuousOn.comp_continuous Complex.continuous_ofReal fun y => hsub (by simp))
      (fun y hy => by
        rw [hderiv_sq (y : ℂ) (hsub (by simp)), norm_mul, norm_mul]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        have hyn : R₀ ≤ ‖(y : ℂ)‖ := by simpa [Complex.norm_real, Real.norm_eq_abs] using hy
        obtain ⟨_, hb0, hb1, _⟩ := hbounds (y : ℂ) (by simp) hyn
        have hypos : 0 < |y| := by linarith
        have hnorm : ‖(y : ℂ)‖ = |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm] at hb0 hb1
        calc
          2 * ‖pearceyLambda (T : ℂ) (y : ℂ)‖ * ‖deriv (pearceyLambda (T : ℂ)) (y : ℂ)‖
            ≤ 2 * (C * |y| ^ (1 / 3 : ℝ)) * (C * |y| ^ (-(2 / 3 : ℝ))) := by gcongr
          _ = 2 * C ^ 2 * (|y| ^ (1 / 3 : ℝ) * |y| ^ (-(2 / 3 : ℝ))) := by ring
          _ = 2 * C ^ 2 * |y| ^ (-(4 / 3 : ℝ) + 1) := by rw [← Real.rpow_add hypos]; norm_num)
  have hint3 : ∀ x : ℝ, ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (deriv (pearceyLambda (T : ℂ))) (y : ℂ) / ((y : ℂ) - (x : ℂ)))
      {y : ℝ | ε ≤ |y - x|} := fun x =>
    tail_integrable_of_rpow_decay (p := (-2 : ℝ)) (by norm_num) hR₀1 hCnn
      (hΛdd.continuousOn.comp_continuous Complex.continuous_ofReal fun y => hsub (by simp))
      (fun y hy => by
        have hb := (hbounds (y : ℂ) (by simp) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hy)).2.2.2
        rw [show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num]
        simpa [Complex.norm_real, Real.norm_eq_abs] using hb)
  have hmain := benjamin_ono_string_of_complex_ode hΩ hsub hΛ T
    (fun y => pearceyLambda_complex_ode T (pearceyTau_ne_zero_real T y))
    (fun y => pearceyUV_wronskian_identity T y)
    hdecay1 hdecay2 hdecay3 hint1 hint2 hint3 X
  have hUeq : (fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).re) = pearceyU T :=
    funext fun y => (pearceyU_eq_re_pearceyLambda T y).symm
  have hVeq : (fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).im) = pearceyV T := rfl
  have hintU : ∀ ε > 0, IntegrableOn (fun y : ℝ => deriv (pearceyU T) y / (y - X))
      {y : ℝ | ε ≤ |y - X|} := by
    intro ε hε
    have hre := Complex.reCLM.integrable_comp (hint1 X ε hε)
    refine hre.congr ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_le measurable_const (by fun_prop))] with y _
    simp only [Complex.reCLM_apply]
    have hdU : deriv (pearceyU T) y = (deriv (pearceyLambda (T : ℂ)) (y : ℂ)).re := by
      rw [← hUeq]
      exact (hasDerivAt_re_of_holomorphic hΩ hΛ (hsub (by simp))).deriv
    rw [hdU]
    have : ((y : ℂ) - (X : ℂ)) = ((y - X : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_ofReal_re]
  have hintU2 : ∀ ε > 0, IntegrableOn (fun y : ℝ => deriv (fun t => pearceyU T t ^ 2) y / (y - X))
      {y : ℝ | ε ≤ |y - X|} := by
    intro ε hε
    have hU2_eq : (fun y : ℝ => pearceyU T y ^ 2) =
        fun y : ℝ => (-(1 / 2 : ℝ) * ((pearceyLambda (T : ℂ) (y : ℂ) ^ 2).re) +
          2 * deriv (pearceyV T) y) + T := by
      ext y
      have hQ := pearceyUV_wronskian_identity T y
      rw [← pearceyU_eq_re_pearceyLambda T y] at hQ
      change 3 * pearceyU T y ^ 2 - pearceyV T y ^ 2 - 4 * deriv (pearceyV T) y - 2 * T = 0 at hQ
      have hsq : (pearceyLambda (T : ℂ) (y : ℂ) ^ 2).re =
          pearceyU T y ^ 2 - pearceyV T y ^ 2 := by
        rw [← hUeq]
        simp [pearceyV, sq, mul_re]
      rw [hsq]
      linarith
    have hdiff1 : Differentiable ℝ (fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ) ^ 2).re) :=
      fun y => (hasDerivAt_re_of_holomorphic hΩ hΛ2 (hsub (by simp))).differentiableAt
    have hdiff2 : Differentiable ℝ (deriv (pearceyV T)) := by
      have heq : deriv (pearceyV T) = fun y : ℝ => (deriv (pearceyLambda (T : ℂ)) (y : ℂ)).im :=
        funext fun y => (hasDerivAt_im_of_holomorphic hΩ hΛ (hsub (by simp))).deriv
      rw [heq]
      exact fun y => (hasDerivAt_im_of_holomorphic hΩ hΛd (hsub (by simp))).differentiableAt
    have hre2 := (Complex.reCLM.integrable_comp (hint2 X ε hε)).const_mul (-(1 / 2 : ℝ))
    have him3 := (Complex.imCLM.integrable_comp (hint3 X ε hε)).const_mul 2
    refine (hre2.add him3).congr ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_le measurable_const (by fun_prop))] with y _
    simp only [Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [hU2_eq, deriv_add_const, deriv_fun_add (hdiff1.const_mul _ y) (hdiff2.const_mul _ y),
      deriv_const_mul_field, deriv_const_mul_field]
    have hd1 : deriv (fun t : ℝ => (pearceyLambda (T : ℂ) (t : ℂ) ^ 2).re) y =
        (deriv (fun z => pearceyLambda (T : ℂ) z ^ 2) (y : ℂ)).re :=
      (hasDerivAt_re_of_holomorphic hΩ hΛ2 (hsub (by simp))).deriv
    have hd2 : deriv (deriv (pearceyV T)) y = (deriv (deriv (pearceyLambda (T : ℂ))) (y : ℂ)).im := by
      have heq : deriv (pearceyV T) = fun t : ℝ => (deriv (pearceyLambda (T : ℂ)) (t : ℂ)).im :=
        funext fun t => (hasDerivAt_im_of_holomorphic hΩ hΛ (hsub (by simp))).deriv
      rw [heq]
      exact (hasDerivAt_im_of_holomorphic hΩ hΛd (hsub (by simp))).deriv
    rw [hd1, hd2]
    have : ((y : ℂ) - (X : ℂ)) = ((y - X : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_ofReal_re, div_ofReal_im]
    ring
  rw [hUeq, hVeq] at hmain
  exact ⟨hintU, hintU2, hmain.1, hmain.2.1, hmain.2.2⟩

theorem pearcey_benjamin_ono_pde (T X : ℝ) :
    deriv (fun t : ℝ => pearceyU t X) T + deriv (fun y : ℝ => pearceyU T y ^ 2) X =
      deriv (nonlocalD (pearceyU T)) X := by
  have htau : pearceyTau (T : ℂ) (X : ℂ) ≠ 0 := pearceyTau_ne_zero_real T X
  have hd_tau_T : HasDerivAt (fun t : ℝ => pearceyTau (t : ℂ) (X : ℂ))
      (I * deriv (deriv (pearceyTau (T : ℂ))) (X : ℂ)) T :=
    (hasDerivAt_pearceyTau_T (T : ℂ) (X : ℂ)).comp_ofReal
  have hd_tau1_T : HasDerivAt (fun t : ℝ => deriv (pearceyTau (t : ℂ)) (X : ℂ))
      (I * deriv (deriv (deriv (pearceyTau (T : ℂ)))) (X : ℂ)) T := by
    have heq : (fun t : ℂ => deriv (pearceyTau t) (X : ℂ)) =
        fun t => pearceyMoment 1 0 t (X : ℂ) := funext fun t => deriv_pearceyTau t (X : ℂ)
    have h1 := hasDerivAt_pearceyMoment_T 1 0 (T : ℂ) (X : ℂ)
    rw [← heq, ← deriv3_pearceyTau] at h1
    exact h1.comp_ofReal
  have hd_Lam_T : HasDerivAt (fun t : ℝ => pearceyLambda (t : ℂ) (X : ℂ))
      (I * deriv (deriv (pearceyLambda (T : ℂ))) (X : ℂ) +
        pearceyLambda (T : ℂ) (X : ℂ) * deriv (pearceyLambda (T : ℂ)) (X : ℂ)) T := by
    have hdiv := (hd_tau1_T.fun_div hd_tau_T htau).const_mul (2 * I)
    obtain ⟨hL1, hL2⟩ := pearceyLambda_deriv_formulas T htau
    have hfun : (fun t : ℝ => pearceyLambda (t : ℂ) (X : ℂ)) =
        fun t : ℝ => 2 * I * (deriv (pearceyTau (t : ℂ)) (X : ℂ) / pearceyTau (t : ℂ) (X : ℂ)) := rfl
    rw [hfun]
    convert hdiv using 1
    rw [hL1, hL2]
    unfold pearceyLambda
    field_simp [htau]
    ring
  have hUT : deriv (fun t : ℝ => pearceyU t X) T =
      -(deriv (deriv (pearceyV T)) X) +
      pearceyU T X * deriv (pearceyU T) X - pearceyV T X * deriv (pearceyV T) X := by
    have heq : (fun t : ℝ => pearceyU t X) = fun t : ℝ => (pearceyLambda (t : ℂ) (X : ℂ)).re :=
      funext fun t => pearceyU_eq_re_pearceyLambda t X
    have hre_T : HasDerivAt (fun t : ℝ => (pearceyLambda (t : ℂ) (X : ℂ)).re)
        (I * deriv (deriv (pearceyLambda (T : ℂ))) (X : ℂ) +
          pearceyLambda (T : ℂ) (X : ℂ) * deriv (pearceyLambda (T : ℂ)) (X : ℂ)).re T := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt T hd_Lam_T
    rw [heq, hre_T.deriv]
    set Ω : Set ℂ := {z : ℂ | pearceyTau (T : ℂ) z ≠ 0}
    have hΩ : IsOpen Ω := isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
    have hΛ : DifferentiableOn ℂ (pearceyLambda (T : ℂ)) Ω := differentiableOn_pearceyLambda T
    have hΛd : DifferentiableOn ℂ (deriv (pearceyLambda (T : ℂ))) Ω := hΛ.deriv hΩ
    have hU' : deriv (pearceyU T) X = (deriv (pearceyLambda (T : ℂ)) (X : ℂ)).re := by
      have : pearceyU T = fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).re :=
        funext fun y => pearceyU_eq_re_pearceyLambda T y
      rw [this]
      exact (hasDerivAt_re_of_holomorphic hΩ hΛ htau).deriv
    have hV' : deriv (pearceyV T) X = (deriv (pearceyLambda (T : ℂ)) (X : ℂ)).im :=
      (hasDerivAt_im_of_holomorphic hΩ hΛ htau).deriv
    have hV'' : deriv (deriv (pearceyV T)) X = (deriv (deriv (pearceyLambda (T : ℂ))) (X : ℂ)).im := by
      have heqv : deriv (pearceyV T) = fun y : ℝ => (deriv (pearceyLambda (T : ℂ)) (y : ℂ)).im :=
        funext fun y => (hasDerivAt_im_of_holomorphic hΩ hΛ (pearceyTau_ne_zero_real T y)).deriv
      rw [heqv]
      exact (hasDerivAt_im_of_holomorphic hΩ hΛd htau).deriv
    rw [hU', hV', hV'', pearceyU_eq_re_pearceyLambda T X]
    simp [pearceyV, add_re, mul_re, I_re, I_im]
    ring
  have hQ_deriv : 6 * pearceyU T X * deriv (pearceyU T) X -
      2 * pearceyV T X * deriv (pearceyV T) X - 4 * deriv (deriv (pearceyV T)) X = 0 := by
    set Ω : Set ℂ := {z : ℂ | pearceyTau (T : ℂ) z ≠ 0}
    have hΩ : IsOpen Ω := isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
    have hΛ : DifferentiableOn ℂ (pearceyLambda (T : ℂ)) Ω := differentiableOn_pearceyLambda T
    have hΛd : DifferentiableOn ℂ (deriv (pearceyLambda (T : ℂ))) Ω := hΛ.deriv hΩ
    have hU_diff : HasDerivAt (pearceyU T) (deriv (pearceyU T) X) X := by
      have : pearceyU T = fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).re :=
        funext fun y => pearceyU_eq_re_pearceyLambda T y
      rw [this]
      exact (hasDerivAt_re_of_holomorphic hΩ hΛ htau).differentiableAt.hasDerivAt
    have hV_diff : HasDerivAt (pearceyV T) (deriv (pearceyV T) X) X :=
      (hasDerivAt_im_of_holomorphic hΩ hΛ htau).differentiableAt.hasDerivAt
    have hVd_diff : HasDerivAt (deriv (pearceyV T)) (deriv (deriv (pearceyV T)) X) X := by
      have heqv : deriv (pearceyV T) = fun y : ℝ => (deriv (pearceyLambda (T : ℂ)) (y : ℂ)).im :=
        funext fun y => (hasDerivAt_im_of_holomorphic hΩ hΛ (pearceyTau_ne_zero_real T y)).deriv
      rw [heqv]
      exact (hasDerivAt_im_of_holomorphic hΩ hΛd htau).differentiableAt.hasDerivAt
    have hQfun : (fun y : ℝ => 3 * pearceyU T y ^ 2 - pearceyV T y ^ 2 -
        4 * deriv (pearceyV T) y - 2 * T) = fun _ => 0 := by
      ext y
      have h := pearceyUV_wronskian_identity T y
      rwa [← pearceyU_eq_re_pearceyLambda T y] at h
    have hU2 : HasDerivAt (fun y : ℝ => pearceyU T y ^ 2) (2 * pearceyU T X * deriv (pearceyU T) X) X := by
      convert hU_diff.fun_mul hU_diff using 1
      · ext y; ring
      · ring
    have hV2 : HasDerivAt (fun y : ℝ => pearceyV T y ^ 2) (2 * pearceyV T X * deriv (pearceyV T) X) X := by
      convert hV_diff.fun_mul hV_diff using 1
      · ext y; ring
      · ring
    have hQhd : HasDerivAt (fun y : ℝ => 3 * pearceyU T y ^ 2 - pearceyV T y ^ 2 -
        4 * deriv (pearceyV T) y - 2 * T)
        (6 * pearceyU T X * deriv (pearceyU T) X -
          2 * pearceyV T X * deriv (pearceyV T) X - 4 * deriv (deriv (pearceyV T)) X) X := by
      have h1 := (hU2.const_mul 3).fun_sub hV2
      have h2 := (h1.fun_sub (hVd_diff.const_mul 4)).sub_const (2 * T)
      convert h2 using 1
      ring
    have hd0 : deriv (fun y : ℝ => 3 * pearceyU T y ^ 2 - pearceyV T y ^ 2 -
        4 * deriv (pearceyV T) y - 2 * T) X = 0 := by
      rw [hQfun]; simp
    rw [hQhd.deriv] at hd0
    exact hd0
  have hU2x : deriv (fun y : ℝ => pearceyU T y ^ 2) X = 2 * pearceyU T X * deriv (pearceyU T) X := by
    set Ω : Set ℂ := {z : ℂ | pearceyTau (T : ℂ) z ≠ 0}
    have hΩ : IsOpen Ω := isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
    have hΛ : DifferentiableOn ℂ (pearceyLambda (T : ℂ)) Ω := differentiableOn_pearceyLambda T
    have hU_diff : HasDerivAt (pearceyU T) (deriv (pearceyU T) X) X := by
      have : pearceyU T = fun y : ℝ => (pearceyLambda (T : ℂ) (y : ℂ)).re :=
        funext fun y => pearceyU_eq_re_pearceyLambda T y
      rw [this]
      exact (hasDerivAt_re_of_holomorphic hΩ hΛ htau).differentiableAt.hasDerivAt
    have hU2 : HasDerivAt (fun y : ℝ => pearceyU T y ^ 2) (2 * pearceyU T X * deriv (pearceyU T) X) X := by
      convert hU_diff.fun_mul hU_diff using 1
      · ext y; ring
      · ring
    exact hU2.deriv
  have hD_eq : nonlocalD (pearceyU T) = deriv (pearceyV T) := by
    ext y
    exact (pearcey_benjamin_ono_string_equation T y).2.2.1.eq_nonlocalD
  rw [hD_eq, hUT, hU2x]
  linarith

end PearceyString
