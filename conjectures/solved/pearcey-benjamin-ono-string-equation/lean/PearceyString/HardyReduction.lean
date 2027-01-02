module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace PearceyString

def HasNonlocalD (f : ℝ → ℝ) (x v : ℝ) : Prop :=
  Tendsto (fun ε : ℝ => -(1 / Real.pi) * ∫ y in {y : ℝ | ε ≤ |y - x|}, deriv f y / (y - x))
    (𝓝[>] (0 : ℝ)) (nhds v)

def nonlocalD (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ))
    (fun ε : ℝ => -(1 / Real.pi) * ∫ y in {y : ℝ | ε ≤ |y - x|}, deriv f y / (y - x))

lemma HasNonlocalD.eq_nonlocalD {f : ℝ → ℝ} {x v : ℝ} (h : HasNonlocalD f x v) :
    nonlocalD f x = v :=
  h.limUnder_eq

lemma HasNonlocalD.const_mul {f : ℝ → ℝ} {x v : ℝ} (c : ℝ)
    (h : HasNonlocalD f x v) :
    HasNonlocalD (fun y => c * f y) x (c * v) := by
  unfold HasNonlocalD at h ⊢
  have h1 := h.const_mul c
  refine h1.congr fun ε => ?_
  have hderiv : (fun y => deriv (fun t => c * f t) y / (y - x)) =
      fun y => c * (deriv f y / (y - x)) := by
    ext y
    rw [deriv_const_mul_field]
    ring
  rw [hderiv, integral_const_mul]
  ring

lemma HasNonlocalD.add {f g : ℝ → ℝ} {x vf vg : ℝ}
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf_int : ∀ ε > 0, IntegrableOn (fun y => deriv f y / (y - x)) {y : ℝ | ε ≤ |y - x|})
    (hg_int : ∀ ε > 0, IntegrableOn (fun y => deriv g y / (y - x)) {y : ℝ | ε ≤ |y - x|})
    (hf : HasNonlocalD f x vf) (hg : HasNonlocalD g x vg) :
    HasNonlocalD (fun y => f y + g y) x (vf + vg) := by
  unfold HasNonlocalD at hf hg ⊢
  have hsum := hf.add hg
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hderiv : (fun y => deriv (fun t => f t + g t) y / (y - x)) =
      fun y => deriv f y / (y - x) + deriv g y / (y - x) := by
    ext y
    rw [deriv_fun_add (hf_diff y) (hg_diff y), add_div]
  rw [hderiv, integral_add (hf_int ε hε) (hg_int ε hε)]
  ring

lemma HasNonlocalD.add_const {f : ℝ → ℝ} {x v : ℝ} (c : ℝ)
    (hf : HasNonlocalD f x v) :
    HasNonlocalD (fun y => f y + c) x v := by
  unfold HasNonlocalD at hf ⊢
  refine hf.congr fun ε => ?_
  have hderiv : (fun y => deriv (fun t => f t + c) y / (y - x)) =
      fun y => deriv f y / (y - x) := by
    ext y
    rw [deriv_add_const]
  rw [hderiv]

private lemma intervalIntegral_exp_subst_pos {G : ℂ → ℂ} (x : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hR : ε < R)
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.im}) :
    (∫ u : ℝ in Real.log ε..Real.log R, G ((x : ℂ) + exp (u : ℂ))) =
      ∫ y : ℝ in (x + ε)..(x + R), G (y : ℂ) / ((y : ℂ) - (x : ℂ)) := by
  have hRpos : 0 < R := lt_trans hε hR
  have h1 : (∫ r : ℝ in ε..R, G (((x + r : ℝ) : ℂ)) / (r : ℂ)) =
      ∫ u : ℝ in Real.log ε..Real.log R, G ((x : ℂ) + exp (u : ℂ)) := by
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := Real.log ε) (b := Real.log R)
      (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ => G (((x + r : ℝ) : ℂ)) / (r : ℂ))
      (fun u _ => Real.hasDerivAt_exp u)
      (Real.continuous_exp.continuousOn)
      (by
        intro r hr
        have hrpos : 0 < r := by
          rcases hr with ⟨u, _, rfl⟩
          exact Real.exp_pos u
        have hcomp_cont : ContinuousOn (fun t : ℝ => G (((x + t : ℝ) : ℂ))) (Ioi (0 : ℝ)) :=
          hcont.comp (by fun_prop) (fun t _ => by simp)
        have hdiv : ContinuousOn (fun t : ℝ => G (((x + t : ℝ) : ℂ)) / (t : ℂ)) (Ioi (0 : ℝ)) :=
          hcomp_cont.div (by fun_prop) (fun t ht => by
            exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
        exact hdiv.continuousAt (isOpen_Ioi.mem_nhds hrpos) |>.continuousWithinAt)
    rw [Real.exp_log hε, Real.exp_log hRpos] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    simp only [Function.comp_apply, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_add]
    field_simp [hexp_ne]
  rw [← h1]
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun y : ℝ => G (y : ℂ) / ((y : ℂ) - (x : ℂ))) x (a := ε) (b := R)
  rw [← hshift]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [Complex.ofReal_add, add_sub_cancel_left]

private lemma intervalIntegral_exp_subst_neg {G : ℂ → ℂ} (x : ℝ) {ε R : ℝ}
    (hε : 0 < ε) (hR : ε < R)
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.im}) :
    -(∫ u : ℝ in Real.log ε..Real.log R, G ((x : ℂ) + exp ((u : ℂ) + (Real.pi : ℂ) * I))) =
      ∫ y : ℝ in (x - R)..(x - ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ)) := by
  have hRpos : 0 < R := lt_trans hε hR
  have h1 : (∫ r : ℝ in ε..R, G (((x - r : ℝ) : ℂ)) / (r : ℂ)) =
      ∫ u : ℝ in Real.log ε..Real.log R,
        G ((x : ℂ) + exp ((u : ℂ) + (Real.pi : ℂ) * I)) := by
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := Real.log ε) (b := Real.log R)
      (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ => G (((x - r : ℝ) : ℂ)) / (r : ℂ))
      (fun u _ => Real.hasDerivAt_exp u)
      (Real.continuous_exp.continuousOn)
      (by
        intro r hr
        have hrpos : 0 < r := by
          rcases hr with ⟨u, _, rfl⟩
          exact Real.exp_pos u
        have hcomp_cont : ContinuousOn (fun t : ℝ => G (((x - t : ℝ) : ℂ))) (Ioi (0 : ℝ)) :=
          hcont.comp (by fun_prop) (fun t _ => by simp)
        have hdiv : ContinuousOn (fun t : ℝ => G (((x - t : ℝ) : ℂ)) / (t : ℂ)) (Ioi (0 : ℝ)) :=
          hcomp_cont.div (by fun_prop) (fun t ht => by
            exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
        exact hdiv.continuousAt (isOpen_Ioi.mem_nhds hrpos) |>.continuousWithinAt)
    rw [Real.exp_log hε, Real.exp_log hRpos] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    have hexppi : exp ((u : ℂ) + (Real.pi : ℂ) * I) = -(Real.exp u : ℂ) := by
      rw [exp_add, exp_pi_mul_I, Complex.ofReal_exp]
      ring
    rw [hexppi]
    have harg : ((x - Real.exp u : ℝ) : ℂ) = (x : ℂ) + -(Real.exp u : ℂ) := by
      push_cast
      ring
    simp only [Function.comp_apply, Complex.real_smul, harg]
    field_simp [hexp_ne]
  rw [← h1]
  have hshift := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => G (y : ℂ) / ((y : ℂ) - (x : ℂ))) x (a := ε) (b := R)
  rw [← hshift, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [Complex.ofReal_sub]
  have : ((x : ℂ) - (r : ℂ)) - (x : ℂ) = -(r : ℂ) := by ring
  rw [this, div_neg]

lemma upperHalfPlane_pv_identity {G : ℂ → ℂ} (x : ℝ)
    (hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hG_decay : ∀ η > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖G ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η)
    (hG_int : ∀ ε > 0, IntegrableOn (fun y : ℝ => G (y : ℂ) / ((y : ℂ) - (x : ℂ)))
      {y : ℝ | ε ≤ |y - x|}) :
    Tendsto (fun ε : ℝ => -(1 / Real.pi : ℂ) *
      ∫ y in {y : ℝ | ε ≤ |y - x|}, G (y : ℂ) / ((y : ℂ) - (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (nhds (-I * G (x : ℂ))) := by
  have hfixed : ∀ ε > 0,
      (∫ y in {y : ℝ | ε ≤ |y - x|}, G (y : ℂ) / ((y : ℂ) - (x : ℂ))) =
        I * ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)) := by
    intro ε hε
    have hrect : ∀ R : ℝ, ε < R →
        (∫ y : ℝ in (x + ε)..(x + R), G (y : ℂ) / ((y : ℂ) - (x : ℂ))) +
        (∫ y : ℝ in (x - R)..(x - ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ))) +
        I * (∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))) =
        I * (∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I))) := by
      intro R hR
      have hRpos : 0 < R := lt_trans hε hR
      set z₀ : ℂ := (Real.log ε : ℂ)
      set w₀ : ℂ := (Real.log R : ℂ) + (Real.pi : ℂ) * I
      have hz_re : z₀.re = Real.log ε := by simp [z₀]
      have hz_im : z₀.im = 0 := by simp [z₀]
      have hw_re : w₀.re = Real.log R := by simp [w₀]
      have hw_im : w₀.im = Real.pi := by simp [w₀]
      have hcauchy := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
        (fun w : ℂ => G ((x : ℂ) + exp w)) z₀ w₀
        (by
          refine hG_cont.comp (by fun_prop) ?_
          intro w hw
          have him : w.im ∈ Icc (0 : ℝ) Real.pi := by
            have := hw.2
            rw [hz_im, hw_im, Set.uIcc_of_le Real.pi_pos.le] at this
            exact this
          show 0 ≤ ((x : ℂ) + exp w).im
          rw [add_im, ofReal_im, zero_add, exp_im]
          exact mul_nonneg (Real.exp_pos w.re).le (Real.sin_nonneg_of_mem_Icc him))
        (by
          refine hG_diff.comp (by fun_prop) ?_
          intro w hw
          have him : w.im ∈ Ioo (0 : ℝ) Real.pi := by
            have := hw.2
            rw [hz_im, hw_im, min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at this
            exact this
          show 0 < ((x : ℂ) + exp w).im
          rw [add_im, ofReal_im, zero_add, exp_im]
          exact mul_pos (Real.exp_pos w.re) (Real.sin_pos_of_pos_of_lt_pi him.1 him.2))
      rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
      simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hcauchy
      have hbot := intervalIntegral_exp_subst_pos x hε hR hG_cont
      have htop := intervalIntegral_exp_subst_neg x hε hR hG_cont
      have hright : (∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + exp ((Real.log R : ℂ) + (θ : ℂ) * I))) =
          ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hRpos]
      have hleft : (∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + exp ((Real.log ε : ℂ) + (θ : ℂ) * I))) =
          ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hε]
      rw [hbot, hright, hleft] at hcauchy
      linear_combination hcauchy - htop
    have hsplit_set : {y : ℝ | ε ≤ |y - x|} = Iic (x - ε) ∪ Ici (x + ε) := by
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      constructor
      · intro h
        rcases h with h | h
        · right; linarith
        · left; linarith
      · intro h
        rcases h with h | h
        · right; linarith
        · left; linarith
    have hint_union := hG_int ε hε
    rw [hsplit_set] at hint_union
    have hint_left : IntegrableOn (fun y : ℝ => G (y : ℂ) / ((y : ℂ) - (x : ℂ))) (Iic (x - ε)) :=
      hint_union.mono_set subset_union_left
    have hint_right : IntegrableOn (fun y : ℝ => G (y : ℂ) / ((y : ℂ) - (x : ℂ))) (Ioi (x + ε)) :=
      hint_union.mono_set (Ioi_subset_Ici_self.trans subset_union_right)
    have hdisj : Disjoint (Iic (x - ε)) (Ici (x + ε)) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      simp only [mem_Iic, mem_Ici] at hy1 hy2
      linarith
    have hint_sum : (∫ y in {y : ℝ | ε ≤ |y - x|}, G (y : ℂ) / ((y : ℂ) - (x : ℂ))) =
        (∫ y in Ioi (x + ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ))) +
        (∫ y in Iic (x - ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ))) := by
      rw [hsplit_set, setIntegral_union hdisj measurableSet_Ici hint_left
        (hint_union.mono_set subset_union_right), integral_Ici_eq_integral_Ioi, add_comm]
    have htend_right : Tendsto
        (fun R : ℝ => ∫ y : ℝ in (x + ε)..(x + R), G (y : ℂ) / ((y : ℂ) - (x : ℂ)))
        atTop (nhds (∫ y in Ioi (x + ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ)))) :=
      intervalIntegral_tendsto_integral_Ioi (x + ε) hint_right
        (tendsto_atTop_add_const_left atTop x tendsto_id)
    have htend_left : Tendsto
        (fun R : ℝ => ∫ y : ℝ in (x - R)..(x - ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ)))
        atTop (nhds (∫ y in Iic (x - ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ)))) := by
      have hbot : Tendsto (fun R : ℝ => x - R) atTop atBot := by
        simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop x tendsto_neg_atTop_atBot
      exact intervalIntegral_tendsto_integral_Iic (x - ε) hint_left hbot
    have htend_arc : Tendsto
        (fun R : ℝ => I * ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨R₀, hR₀⟩ := hG_decay (δ / (2 * Real.pi)) (by positivity)
      refine ⟨max R₀ 1, fun R hR => ?_⟩
      rw [dist_zero_right, norm_mul, norm_I, one_mul]
      have hnorm_le : ‖∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤
          (δ / (2 * Real.pi)) * |Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
          rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
          exact hR₀ R (le_trans (le_max_left _ _) hR) θ ⟨hθ.1.le, hθ.2⟩
      rw [sub_zero, abs_of_pos Real.pi_pos] at hnorm_le
      have hcalc : δ / (2 * Real.pi) * Real.pi = δ / 2 := by
        field_simp [Real.pi_pos.ne']
      linarith
    have htotal := (htend_right.add htend_left).add htend_arc
    rw [add_zero, ← hint_sum] at htotal
    have hconst : Tendsto (fun _ : ℝ =>
        I * ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)))
        atTop (nhds (I * ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)))) :=
      tendsto_const_nhds
    have hev : (fun R : ℝ =>
        (∫ y : ℝ in (x + ε)..(x + R), G (y : ℂ) / ((y : ℂ) - (x : ℂ))) +
        (∫ y : ℝ in (x - R)..(x - ε), G (y : ℂ) / ((y : ℂ) - (x : ℂ))) +
        I * (∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I)))) =ᶠ[atTop]
        (fun _ : ℝ => I * ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I))) := by
      filter_upwards [eventually_gt_atTop ε] with R hR
      exact hrect R hR
    exact tendsto_nhds_unique (htotal.congr' hev) hconst
  have hsmall : Tendsto
      (fun ε : ℝ => ∫ θ : ℝ in (0 : ℝ)..Real.pi, G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (nhds ((Real.pi : ℂ) * G (x : ℂ))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hc_at : ContinuousWithinAt G {z : ℂ | 0 ≤ z.im} (x : ℂ) := hG_cont (x : ℂ) (by simp)
    rw [Metric.continuousWithinAt_iff] at hc_at
    obtain ⟨r, hr, hball⟩ := hc_at (δ / (2 * Real.pi)) (by positivity)
    refine ⟨r, hr, fun ε hε_pos hε_dist => ?_⟩
    rw [mem_Ioi] at hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
    have hconst_int : (Real.pi : ℂ) * G (x : ℂ) =
        ∫ _ : ℝ in (0 : ℝ)..Real.pi, G (x : ℂ) := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [dist_eq_norm, hconst_int, ← intervalIntegral.integral_sub]
    · have hle : ‖∫ θ : ℝ in (0 : ℝ)..Real.pi,
          (G ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)) - G (x : ℂ))‖ ≤
          (δ / (2 * Real.pi)) * |Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
          rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
          have hmem : (x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I) ∈ {z : ℂ | 0 ≤ z.im} := by
            show 0 ≤ ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)).im
            rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
              exp_ofReal_mul_I_im]
            exact mul_nonneg hε_pos.le (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩)
          have hdist_z : dist ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)) (x : ℂ) < r := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hε_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hε_dist
          rw [← dist_eq_norm]
          exact (hball hmem hdist_z).le
      rw [sub_zero, abs_of_pos Real.pi_pos] at hle
      have hcalc : δ / (2 * Real.pi) * Real.pi = δ / 2 := by
        field_simp [Real.pi_pos.ne']
      linarith
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le Real.pi_pos.le]
      refine hG_cont.comp (by fun_prop) fun θ hθ => ?_
      show 0 ≤ ((x : ℂ) + (ε : ℂ) * exp ((θ : ℂ) * I)).im
      rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        exp_ofReal_mul_I_im]
      exact mul_nonneg hε_pos.le (Real.sin_nonneg_of_mem_Icc hθ)
    · exact intervalIntegrable_const
  have hmul := (hsmall.const_mul I).const_mul (-(1 / Real.pi : ℂ))
  have htarget : -(1 / Real.pi : ℂ) * (I * ((Real.pi : ℂ) * G (x : ℂ))) = -I * G (x : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi]
  rw [htarget] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [hfixed ε hε]

lemma hasDerivAt_re_of_holomorphic {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    HasDerivAt (fun y : ℝ => (F (y : ℂ)).re) (deriv F (x : ℂ)).re x := by
  have hd : HasDerivAt F (deriv F (x : ℂ)) (x : ℂ) :=
    (hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal

lemma hasDerivAt_im_of_holomorphic {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    HasDerivAt (fun y : ℝ => (F (y : ℂ)).im) (deriv F (x : ℂ)).im x := by
  have hd : HasDerivAt F (deriv F (x : ℂ)) (x : ℂ) :=
    (hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal

lemma hasNonlocalD_re_and_im {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : {z : ℂ | 0 ≤ z.im} ⊆ U) (hF : DifferentiableOn ℂ F U) (x : ℝ)
    (hdecay : ∀ η > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖deriv F ((x : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η)
    (hint : ∀ ε > 0, IntegrableOn (fun y : ℝ => deriv F (y : ℂ) / ((y : ℂ) - (x : ℂ)))
      {y : ℝ | ε ≤ |y - x|}) :
    HasNonlocalD (fun y : ℝ => (F (y : ℂ)).re) x (deriv F (x : ℂ)).im ∧
    HasNonlocalD (fun y : ℝ => (F (y : ℂ)).im) x (-(deriv F (x : ℂ)).re) := by
  have hFd : DifferentiableOn ℂ (deriv F) U := hF.deriv hU
  have hpv := upperHalfPlane_pv_identity (G := deriv F) x
    (hFd.continuousOn.mono hsub)
    (hFd.mono (fun z (hz : 0 < z.im) => hsub hz.le))
    hdecay hint
  have hre_deriv : ∀ y : ℝ, deriv (fun t : ℝ => (F (t : ℂ)).re) y = (deriv F (y : ℂ)).re := fun y =>
    (hasDerivAt_re_of_holomorphic hU hF (hsub (by simp))).deriv
  have him_deriv : ∀ y : ℝ, deriv (fun t : ℝ => (F (t : ℂ)).im) y = (deriv F (y : ℂ)).im := fun y =>
    (hasDerivAt_im_of_holomorphic hU hF (hsub (by simp))).deriv
  constructor
  · have hre := Complex.continuous_re.continuousAt.tendsto.comp hpv
    have hval : (-I * deriv F (x : ℂ)).re = (deriv F (x : ℂ)).im := by simp
    rw [hval] at hre
    unfold HasNonlocalD
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply]
    have h1 : (-(1 / Real.pi : ℂ) *
        ∫ y in {y : ℝ | ε ≤ |y - x|}, deriv F (y : ℂ) / ((y : ℂ) - (x : ℂ))).re =
        -(1 / Real.pi) * (∫ y in {y : ℝ | ε ≤ |y - x|}, deriv F (y : ℂ) / ((y : ℂ) - (x : ℂ))).re := by
      have : -(1 / Real.pi : ℂ) = ((-(1 / Real.pi) : ℝ) : ℂ) := by push_cast; ring
      rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [h1, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint ε hε)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_le measurable_const (by fun_prop)) fun y _ => ?_
    rw [hre_deriv y, Complex.reCLM_apply]
    have : ((y : ℂ) - (x : ℂ)) = ((y - x : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_ofReal_re]
  · have him := Complex.continuous_im.continuousAt.tendsto.comp hpv
    have hval : (-I * deriv F (x : ℂ)).im = -(deriv F (x : ℂ)).re := by simp
    rw [hval] at him
    unfold HasNonlocalD
    refine him.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply]
    have h1 : (-(1 / Real.pi : ℂ) *
        ∫ y in {y : ℝ | ε ≤ |y - x|}, deriv F (y : ℂ) / ((y : ℂ) - (x : ℂ))).im =
        -(1 / Real.pi) * (∫ y in {y : ℝ | ε ≤ |y - x|}, deriv F (y : ℂ) / ((y : ℂ) - (x : ℂ))).im := by
      have : -(1 / Real.pi : ℂ) = ((-(1 / Real.pi) : ℝ) : ℂ) := by push_cast; ring
      rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rw [h1, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint ε hε)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_le measurable_const (by fun_prop)) fun y _ => ?_
    rw [him_deriv y, Complex.imCLM_apply]
    have : ((y : ℂ) - (x : ℂ)) = ((y - x : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_ofReal_im]

theorem benjamin_ono_string_of_complex_ode {Λ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsub : {z : ℂ | 0 ≤ z.im} ⊆ Ω) (hΛ : DifferentiableOn ℂ Λ Ω) (T : ℝ)
    (hode : ∀ X : ℝ, (X : ℂ) + (T : ℂ) * Λ (X : ℂ) - (1 / 2 : ℂ) * Λ (X : ℂ) ^ 3 -
      3 * I * Λ (X : ℂ) * deriv Λ (X : ℂ) + 2 * deriv (deriv Λ) (X : ℂ) = 0)
    (hQ : ∀ X : ℝ, 3 * (Λ (X : ℂ)).re ^ 2 - (Λ (X : ℂ)).im ^ 2 -
      4 * deriv (fun y : ℝ => (Λ (y : ℂ)).im) X - 2 * T = 0)
    (hdecay1 : ∀ X : ℝ, ∀ η > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖deriv Λ ((X : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η)
    (hdecay2 : ∀ X : ℝ, ∀ η > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖deriv (fun z => Λ z ^ 2) ((X : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η)
    (hdecay3 : ∀ X : ℝ, ∀ η > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖deriv (deriv Λ) ((X : ℂ) + (R : ℂ) * exp ((θ : ℂ) * I))‖ ≤ η)
    (hint1 : ∀ X : ℝ, ∀ ε > 0, IntegrableOn (fun y : ℝ => deriv Λ (y : ℂ) / ((y : ℂ) - (X : ℂ)))
      {y : ℝ | ε ≤ |y - X|})
    (hint2 : ∀ X : ℝ, ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (fun z => Λ z ^ 2) (y : ℂ) / ((y : ℂ) - (X : ℂ)))
      {y : ℝ | ε ≤ |y - X|})
    (hint3 : ∀ X : ℝ, ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (deriv Λ) (y : ℂ) / ((y : ℂ) - (X : ℂ)))
      {y : ℝ | ε ≤ |y - X|})
    (X : ℝ) :
    let U : ℝ → ℝ := fun y => (Λ (y : ℂ)).re
    let V : ℝ → ℝ := fun y => (Λ (y : ℂ)).im
    HasNonlocalD U X (deriv V X) ∧
    HasNonlocalD (fun y => U y ^ 2) X (-deriv (fun y => U y * V y) X - 2 * deriv (deriv U) X) ∧
    X - 2 * U X * T + 4 * U X ^ 3 - 6 * U X * nonlocalD U X -
      3 * nonlocalD (fun y => U y ^ 2) X - 4 * deriv (deriv U) X = 0 := by
  intro U V
  have hΛd : DifferentiableOn ℂ (deriv Λ) Ω := hΛ.deriv hΩ
  have hΛ2 : DifferentiableOn ℂ (fun z => Λ z ^ 2) Ω := by
    convert hΛ.mul hΛ using 1
    ext z
    simp [Pi.mul_apply, sq]
  have hU_deriv : ∀ y : ℝ, deriv U y = (deriv Λ (y : ℂ)).re := fun y =>
    (hasDerivAt_re_of_holomorphic hΩ hΛ (hsub (by simp))).deriv
  have hV_deriv : ∀ y : ℝ, deriv V y = (deriv Λ (y : ℂ)).im := fun y =>
    (hasDerivAt_im_of_holomorphic hΩ hΛ (hsub (by simp))).deriv
  have hU_diff : Differentiable ℝ U := fun y =>
    (hasDerivAt_re_of_holomorphic hΩ hΛ (hsub (by simp))).differentiableAt
  have hV_diff : Differentiable ℝ V := fun y =>
    (hasDerivAt_im_of_holomorphic hΩ hΛ (hsub (by simp))).differentiableAt
  have hU2_deriv : ∀ y : ℝ, deriv (fun t => U t ^ 2 - V t ^ 2) y =
      (deriv (fun z => Λ z ^ 2) (y : ℂ)).re := by
    intro y
    have heq : (fun t : ℝ => (Λ (t : ℂ) ^ 2).re) = fun t => U t ^ 2 - V t ^ 2 := by
      ext t
      simp [U, V, sq, mul_re]
    rw [← heq]
    exact (hasDerivAt_re_of_holomorphic hΩ hΛ2 (hsub (by simp))).deriv
  have hUV_deriv : ∀ y : ℝ, 2 * deriv (fun t => U t * V t) y =
      (deriv (fun z => Λ z ^ 2) (y : ℂ)).im := by
    intro y
    have heq : (fun t : ℝ => (Λ (t : ℂ) ^ 2).im) = fun t => 2 * (U t * V t) := by
      ext t
      simp only [U, V, sq, mul_im]
      ring
    have h1 := (hasDerivAt_im_of_holomorphic hΩ hΛ2 (x := y) (hsub (by simp))).deriv
    rw [heq, deriv_const_mul_field] at h1
    exact h1
  have hU2_diff : Differentiable ℝ (fun t => U t ^ 2 - V t ^ 2) := by
    convert (hU_diff.mul hU_diff).sub (hV_diff.mul hV_diff) using 1
    ext t
    simp [Pi.sub_apply, Pi.mul_apply, sq]
  have hVd_diff : Differentiable ℝ (deriv V) := by
    have heq : deriv V = fun t : ℝ => (deriv Λ (t : ℂ)).im := funext hV_deriv
    rw [heq]
    exact fun y => (hasDerivAt_im_of_holomorphic hΩ hΛd (hsub (by simp))).differentiableAt
  have hUdd : deriv (deriv U) X = (deriv (deriv Λ) (X : ℂ)).re := by
    have heq : deriv U = fun t : ℝ => (deriv Λ (t : ℂ)).re := funext hU_deriv
    rw [heq]
    exact (hasDerivAt_re_of_holomorphic hΩ hΛd (hsub (by simp))).deriv
  have hD_U : HasNonlocalD U X (deriv V X) := by
    have h1 := (hasNonlocalD_re_and_im hΩ hsub hΛ X (hdecay1 X) (hint1 X)).1
    rwa [← hV_deriv X] at h1
  have hD_U2_sub_V2 : HasNonlocalD (fun y => U y ^ 2 - V y ^ 2) X
      (2 * deriv (fun y => U y * V y) X) := by
    have h1 := (hasNonlocalD_re_and_im hΩ hsub hΛ2 X (hdecay2 X) (hint2 X)).1
    have heq : (fun t : ℝ => (Λ (t : ℂ) ^ 2).re) = fun t => U t ^ 2 - V t ^ 2 := by
      ext t
      simp [U, V, sq, mul_re]
    rw [heq, ← hUV_deriv X] at h1
    exact h1
  have hD_Vd : HasNonlocalD (deriv V) X (-deriv (deriv U) X) := by
    have h1 := (hasNonlocalD_re_and_im hΩ hsub hΛd X (hdecay3 X) (hint3 X)).2
    have heq : (fun t : ℝ => (deriv Λ (t : ℂ)).im) = deriv V := funext fun t => (hV_deriv t).symm
    rw [heq, ← hUdd] at h1
    exact h1
  have hint_U2_sub_V2 : ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (fun t => U t ^ 2 - V t ^ 2) y / (y - X)) {y : ℝ | ε ≤ |y - X|} := by
    intro ε hε
    have hre := Complex.reCLM.integrable_comp (hint2 X ε hε)
    refine hre.congr ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_le measurable_const (by fun_prop))] with y _
    simp only [Complex.reCLM_apply]
    rw [hU2_deriv y]
    have : ((y : ℂ) - (X : ℂ)) = ((y - X : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_ofReal_re]
  have hint_Vd : ∀ ε > 0, IntegrableOn
      (fun y : ℝ => deriv (deriv V) y / (y - X)) {y : ℝ | ε ≤ |y - X|} := by
    intro ε hε
    have him := Complex.imCLM.integrable_comp (hint3 X ε hε)
    refine him.congr ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_le measurable_const (by fun_prop))] with y _
    simp only [Complex.imCLM_apply]
    have hdV : deriv (deriv V) y = (deriv (deriv Λ) (y : ℂ)).im := by
      have heq : deriv V = fun t : ℝ => (deriv Λ (t : ℂ)).im := funext hV_deriv
      rw [heq]
      exact (hasDerivAt_im_of_holomorphic hΩ hΛd (hsub (by simp))).deriv
    rw [hdV]
    have : ((y : ℂ) - (X : ℂ)) = ((y - X : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_ofReal_im]
  have hU2_eq : (fun y : ℝ => U y ^ 2) =
      fun y => (-(1 / 2 : ℝ) * (U y ^ 2 - V y ^ 2) + 2 * deriv V y) + T := by
    ext y
    have hQy := hQ y
    linarith
  have hD_U2 : HasNonlocalD (fun y => U y ^ 2) X
      (-deriv (fun y => U y * V y) X - 2 * deriv (deriv U) X) := by
    have hpart1 := hD_U2_sub_V2.const_mul (-(1 / 2 : ℝ))
    have hpart2 := hD_Vd.const_mul 2
    have hsum := HasNonlocalD.add (hU2_diff.const_mul (-(1 / 2 : ℝ))) (hVd_diff.const_mul 2)
      (fun ε hε => by
        have := (hint_U2_sub_V2 ε hε).const_mul (-(1 / 2 : ℝ))
        refine this.congr ?_
        filter_upwards with y
        rw [deriv_const_mul_field]
        ring)
      (fun ε hε => by
        have := (hint_Vd ε hε).const_mul 2
        refine this.congr ?_
        filter_upwards with y
        rw [deriv_const_mul_field]
        ring)
      hpart1 hpart2
    have hfin := hsum.add_const T
    rw [← hU2_eq] at hfin
    convert hfin using 1
    ring
  refine ⟨hD_U, hD_U2, ?_⟩
  rw [hD_U.eq_nonlocalD, hD_U2.eq_nonlocalD]
  have hode_re : ((X : ℂ) + (T : ℂ) * Λ (X : ℂ) - (1 / 2 : ℂ) * Λ (X : ℂ) ^ 3 -
      3 * I * Λ (X : ℂ) * deriv Λ (X : ℂ) + 2 * deriv (deriv Λ) (X : ℂ)).re = 0 := by
    rw [hode X, zero_re]
  have hUV_X : deriv (fun y => U y * V y) X = U X * deriv V X + deriv U X * V X := by
    have hd := (hU_diff X).hasDerivAt.fun_mul (hV_diff X).hasDerivAt
    rw [hd.deriv]
    ring
  have hode_real : X + T * U X - (1 / 2) * (U X ^ 3 - 3 * U X * V X ^ 2) +
      3 * (U X * deriv V X + deriv U X * V X) + 2 * deriv (deriv U) X = 0 := by
    have hpow3 : (Λ (X : ℂ) ^ 3).re = U X ^ 3 - 3 * U X * V X ^ 2 := by
      simp only [U, V, pow_succ, pow_zero, one_mul, mul_re, mul_im]
      ring
    have hmid : (3 * I * Λ (X : ℂ) * deriv Λ (X : ℂ)).re =
        -3 * (U X * deriv V X + deriv U X * V X) := by
      have hU' := hU_deriv X
      have hV' := hV_deriv X
      have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      rw [h3]
      simp only [U, V, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] at hU' hV' ⊢
      rw [hU', hV']
      ring
    have h2re : (2 * deriv (deriv Λ) (X : ℂ)).re = 2 * deriv (deriv U) X := by
      rw [hUdd]
      simp [mul_re]
    have h12 : ((1 / 2 : ℂ) * Λ (X : ℂ) ^ 3).re = (1 / 2) * (Λ (X : ℂ) ^ 3).re := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [add_re, sub_re, sub_re, add_re, ofReal_re, h2re, hmid, h12, hpow3] at hode_re
    have hTU : ((T : ℂ) * Λ (X : ℂ)).re = T * U X := by
      simp [U, mul_re]
    rw [hTU] at hode_re
    linarith
  have hQX := hQ X
  linear_combination hode_real + (3 / 2) * U X * hQX + 3 * hUV_X

end PearceyString
