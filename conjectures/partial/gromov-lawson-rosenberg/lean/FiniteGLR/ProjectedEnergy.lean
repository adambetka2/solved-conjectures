module

public import FiniteGLR.WeightedTrace
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

variable {u : Field} {v : ℝ → ℂ}
open scoped RealInnerProductSpace

theorem regular_field {z : ℂ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (h : ∀ t, u t turn = z * u t 0) : Section z u := by
  refine ⟨hu.continuous,?_,?_,?_,?_,h⟩
  · have he (x : ℝ × ℝ) :
        Function.uncurry (radial u) x = fderiv ℝ (Function.uncurry u) x (1,0) := by
      have hh : HasDerivAt (fun s => (s,x.2)) ((1,0) : ℝ × ℝ) x.1 := by
        simpa using (((hasDerivAt_id' x.1).hasFDerivAt.prodMk
          (hasDerivAt_const x.1 x.2).hasFDerivAt).hasDerivAt)
      exact (((hu.differentiable one_ne_zero x).hasFDerivAt).comp_hasDerivAt
        (f := fun s => (s,x.2)) x.1 hh).deriv
    rw [funext he]
    exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · have he (x : ℝ × ℝ) :
        Function.uncurry (angular u) x = fderiv ℝ (Function.uncurry u) x (0,1) := by
      have hh : HasDerivAt (fun s => (x.1,s)) ((0,1) : ℝ × ℝ) x.2 := by
        simpa using (((hasDerivAt_const x.2 x.1).hasFDerivAt.prodMk
          (hasDerivAt_id' x.2).hasFDerivAt).hasDerivAt)
      exact (((hu.differentiable one_ne_zero x).hasFDerivAt).comp_hasDerivAt
        (f := fun s => (x.1,s)) x.2 hh).deriv
    rw [funext he]
    exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · intro θ
    exact hu.comp (f := fun t => (t,θ)) (contDiff_id.prodMk contDiff_const)
  · intro t
    exact hu.comp (f := fun θ => (t,θ)) (contDiff_const.prodMk contDiff_id)

def shifted (u : Field) (a b : ℝ) (m : ℂ) : Field :=
  fun s φ => u (a + b * s) (φ - π) - m

theorem Periodic.section_shift (hu : Periodic u) (a b : ℝ) (m : ℂ) :
    Section 1 (shifted u a b m) := by
  apply regular_field
  · exact (hu.1.comp (f := fun x : ℝ × ℝ => (a + b * x.1, x.2 - π))
      (by fun_prop)).sub contDiff_const
  · intro t
    rw [shifted,shifted,turn,show 2 * π - π = π by ring,zero_sub,hu.2,one_mul]

theorem Periodic.row (hu : Periodic u) (t : ℝ) : ContDiff ℝ 1 (u t) :=
  hu.1.comp (f := fun θ => (t,θ)) (contDiff_const.prodMk contDiff_id)

theorem Periodic.column (hu : Periodic u) (θ : ℝ) : ContDiff ℝ 1 (fun t => u t θ) :=
  hu.1.comp (f := fun t => (t,θ)) (contDiff_id.prodMk contDiff_const)

theorem Periodic.radial_shift (hu : Periodic u) (a b : ℝ) (m : ℂ) (s φ : ℝ) :
    radial (shifted u a b m) s φ = b • radial u (a + b * s) (φ - π) := by
  have hh : HasDerivAt (fun t => a + b * t) b s := by
    simpa using (((hasDerivAt_id' s).const_mul b).const_add a)
  exact ((((hu.column (φ-π)).differentiable one_ne_zero _).hasDerivAt.scomp s hh).sub_const m).deriv

theorem Periodic.angular_shift (hu : Periodic u) (a b : ℝ) (m : ℂ) (s φ : ℝ) :
    angular (shifted u a b m) s φ = angular u (a + b * s) (φ - π) := by
  have hh := ((hu.row (a+b*s)).differentiable one_ne_zero (φ-π)).hasDerivAt
  have he := ((hh.scomp φ ((hasDerivAt_id' φ).sub_const π)).sub_const m).deriv
  rw [one_smul] at he
  exact he

def gDensity (u : Field) : Profile :=
  fun t θ => ‖radial u t θ‖ ^ 2 + ‖angular u t θ‖ ^ 2

def gSlice (u : Field) (t : ℝ) : ℝ := ∫ θ in -π..π, gDensity u t θ

theorem Periodic.normal_shift (hu : Periodic u) (a b T : ℝ) (hb : |b| = 1) (m : ℂ) :
    normal T (shifted u a b m) = 4 * ∫ s in (0 : ℝ)..T, gSlice u (a + b * s) := by
  unfold normal
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  simp_rw [hu.radial_shift, hu.angular_shift, norm_smul,Real.norm_eq_abs,hb,one_mul]
  have he := intervalIntegral.integral_comp_sub_right (a := 0) (b := turn) (gDensity u (a+b*s)) π
  rw [zero_sub,turn, show 2 * π - π = π by ring] at he
  exact he

def center (v : ℝ → ℂ) : ℂ := turn⁻¹ • (∫ θ in -π..π, v θ)

theorem shift_mean (hv : Continuous v) :
    (∫ θ in (0 : ℝ)..turn, v (θ - π) - center v) = 0 := by
  rw [intervalIntegral.integral_sub (f := fun θ => v (θ - π)) (g := fun _ => center v)
      ((hv.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,intervalIntegral.integral_comp_sub_right,
      zero_sub,show turn - π = π by unfold turn; ring,sub_zero,center,smul_smul,
      mul_inv_cancel₀ turn_pos.ne',one_smul,sub_self]

theorem mass_variance (m : ℂ) (u : Field) (a b : ℝ) :
    mass (shifted u a b m 0) = variance m (u a) := by
  have he := intervalIntegral.integral_comp_sub_right (a := 0) (b := turn)
    (fun θ => ‖u a θ - m‖ ^ 2) π
  rw [zero_sub,show turn - π = π by unfold turn; ring] at he
  simpa only [mass,shifted,variance,mul_zero,add_zero] using he

theorem Periodic.side (hu : Periodic u) (hd : 0 < d) (hT : 0 < T) (hc : 2 ≤ cosh T)
    (a b : ℝ) (hb : |b| = 1) (hz : zeroTrace d T (u a)) :
    2 / radius d T * edge d T (u a) ≤ 4 * ∫ s in (0 : ℝ)..T, gSlice u (a + b * s) := by
  let m := center (u a)
  have he := hu.section_shift a b m
  have hh : (∫ θ in (0 : ℝ)..turn, shifted u a b m 0 θ) = 0 := by
    simpa only [shifted,m,mul_zero,add_zero] using shift_mean (hu.row a).continuous
  have hl := he.projected_lower (b := false) hT (by simp) hh
  rw [mass_variance,hu.normal_shift a b T hb] at hl
  exact (edge_variance hd hT hc (hu.row a).continuous hz m).trans hl

theorem Periodic.joint_density (hu : Periodic u) : Joint (gDensity u) := by
  have h := hu.section_shift 0 1 0
  have he : Continuous (fun x : ℝ × ℝ =>
      ‖radial (shifted u 0 1 0) x.1 (x.2+π)‖ ^ 2 + ‖angular (shifted u 0 1 0) x.1 (x.2+π)‖ ^ 2) :=
    ((h.radialC.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).norm.pow 2).add
      ((h.angularC.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).norm.pow 2)
  simpa only [hu.radial_shift,hu.angular_shift,one_smul,one_mul,zero_add,add_sub_cancel_right,
    Joint,Function.uncurry_def,gDensity] using he

theorem Periodic.slice_continuous (hu : Periodic u) : Continuous (gSlice u) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := gDensity u) hu.joint_density (-π) π

theorem Periodic.box_swap (hu : Periodic u) (hT : 0 < T) :
    box T (gDensity u) = ∫ t in -T..T, gSlice u t := by
  have hi : Integrable (Function.uncurry (gDensity u))
      ((volume.restrict (Ioc (-T) T)).prod (volume.restrict (Ioc (-π) π))) := by
    rw [Measure.prod_restrict]
    have hc : Continuous (Function.uncurry (gDensity u)) := hu.joint_density
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [box,gSlice,intervalIntegral.integral_of_le (neg_le_self hT.le),
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  exact (integral_integral_swap hi).symm

theorem Periodic.boundary_eq (hu : Periodic u) (d : ℝ) (hT : 0 < T) :
    boundaryMass d T u = edge d T (u T) + edge d T (u (-T)) := by
  have hi (t : ℝ) : IntervalIntegrable
      (fun θ => scale (focus d T) T θ * ‖u t θ‖ ^ 2) volume (-π) π :=
    ((continuous_scale _ hT.ne').mul ((hu.row t).continuous.norm.pow 2)).intervalIntegrable _ _
  unfold boundaryMass edge
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (hi _) (hi _)

theorem projection_bound : ProjectionBound := by
  rintro d T hd hT hc u ⟨hu,h₁,h₂⟩ p
  have hr := hu.side hd hT hc T (-1) (by norm_num) h₁
  have hl := hu.side hd hT hc (-T) 1 (by norm_num) h₂
  simp only [neg_one_mul,← sub_eq_add_neg] at hr
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at hr
  simp only [one_mul,add_comm (-T)] at hl
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_neg_cancel] at hl
  have hc' := hu.slice_continuous
  have hh := add_le_add hr hl
  rw [add_comm (4 * _),← mul_add,← mul_add,intervalIntegral.integral_add_adjacent_intervals
    (hc'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),← hu.box_swap hT,
    ← hu.boundary_eq d hT] at hh
  rw [robin]
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (add_le_add_left hh _))

theorem radius_parameter (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hrd : r ≤ d / 2) :
    ∃ T : ℝ, 1 ≤ T ∧ 2 ≤ cosh T ∧ radius d T = r := by
  have hh : 2 ≤ d / r := (le_div_iff₀ hr).mpr (by linarith)
  have he := cosh_arcosh (show 1 ≤ d / r by linarith)
  have hp := arcosh_pos (show 1 < d / r by linarith)
  have hc : cosh 1 < 2 := by
    have hu : exp (-1) < 1 := by simp
    rw [cosh_eq]
    linarith [exp_one_lt_three]
  refine ⟨arcosh (d / r),?_,by rwa [he],?_⟩
  · have hl := cosh_le_cosh.mp (hc.le.trans (hh.trans_eq he.symm))
    rwa [abs_one,abs_of_pos hp] at hl
  · rw [radius,he]
    field_simp

theorem separation : Separation := by
  obtain ⟨u,ht,h⟩ := pair_escape
  refine ⟨u,ht,?_⟩
  intro p hp
  obtain ⟨δ,hδ,he⟩ := h p hp
  refine ⟨δ,hδ,?_⟩
  intro d hd hdδ r hr hrd
  obtain ⟨T,hT,hc,heq⟩ := radius_parameter hd hr hrd
  have ht' : 0 < T := by linarith
  obtain ⟨hi,hm,hn⟩ := he d hd hdδ T hT
  exact ⟨T,ht',heq,hi,hm,hn,fun v hv hvm =>
    (le_div_iff₀ hvm).mpr (projection_bound d T hd ht' hc v hv p)⟩

def sineField : Field := fun t θ => ↑(denom t θ * sin θ)

theorem sine_mean (d : ℝ) (ht : t ≠ 0) : zeroTrace d t (sineField t) := by
  have he (θ : ℝ) : scale (focus d t) t θ • sineField t θ =
      (↑(focus d t) : ℂ) * ↑(sin θ) := by
    have hh := denom_pos ht θ
    rw [scale,sineField,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_mul]
    congr 1
    field_simp
  have h : (∫ θ in -π..π, sin θ) = 0 := by
    have hd (θ : ℝ) : HasDerivAt (fun t => -cos t) (sin θ) θ := by
      simpa only [neg_neg,Pi.neg_def] using (hasDerivAt_cos θ).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (continuous_sin.intervalIntegrable _ _), cos_neg,sub_self]
  unfold zeroTrace
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    (show (∫ θ in -π..π, (↑(sin θ) : ℂ)) = ↑(∫ θ in -π..π, sin θ) from
      Complex.ofRealCLM.intervalIntegral_comp_comm (continuous_sin.intervalIntegrable _ _)),
    h,Complex.ofReal_zero,mul_zero]

theorem projected_nonempty (hd : 0 < d) (hT : 0 < T) :
    ∃ v, Projected d T v ∧ 0 < volumeMass d T v := by
  have hp := focus_pos hd hT
  refine ⟨sineField,⟨⟨?_,?_⟩,sine_mean d hT.ne',?_⟩,?_⟩
  · have hh : ContDiff ℝ 1 Complex.ofReal := Complex.ofRealCLM.contDiff
    unfold sineField denom
    simp only [Function.uncurry_def]
    fun_prop
  · intro t
    simp [sineField]
  · have hh : sineField (-T) = sineField T := by funext θ; simp [sineField,denom]
    rw [hh]
    exact sine_mean d hT.ne'
  · have he (t θ : ℝ) : scale (focus d T) t θ ^ 2 * ‖sineField t θ‖ ^ 2 =
        focus d T ^ 2 * sin θ ^ 2 := by
      by_cases h : denom t θ = 0
      · have hc : cos θ = 1 := by unfold denom at h; linarith [one_le_cosh t,cos_le_one θ]
        have hs : sin θ = 0 := by nlinarith [sin_sq_add_cos_sq θ]
        simp [scale,h,hs]
      · rw [scale,sineField,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        field_simp
    unfold volumeMass box
    simp_rw [he, intervalIntegral.integral_const, smul_eq_mul]
    have hn : Continuous (fun θ => (T - -T) * (focus d T ^ 2 * sin θ ^ 2)) := by fun_prop
    have he' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (neg_lt_self pi_pos) (continuousOn_const (c := (0 : ℝ))) hn.continuousOn
      (fun x _ => by simp only [sub_neg_eq_add]; positivity)
      (show ∃ θ ∈ Icc (-π) π, 0 < (T - -T) * (focus d T ^ 2 * sin θ ^ 2) from
        ⟨π / 2,⟨by linarith [pi_pos],by linarith [pi_pos]⟩,by
          rw [sin_pi_div_two,sub_neg_eq_add]
          positivity⟩)
    simpa using he'

end FiniteGLR.Collar.Bipolar
end
