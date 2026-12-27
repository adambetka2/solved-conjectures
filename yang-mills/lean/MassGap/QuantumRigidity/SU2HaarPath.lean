module

public import MassGap.QuantumRigidity.SU2ElectricPacket
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SU2ElectricPacket

namespace YMMassGap.QuantumRigidity.SU2HaarPath

private theorem circle_polar (x y : ℝ) :
    ∃ t : ℝ, |t| ≤ Real.pi ∧
      x = Real.sqrt (x^2+y^2)*Real.cos t ∧ y = Real.sqrt (x^2+y^2)*Real.sin t := by
  let z : ℂ := ⟨x,y⟩
  have hn : ‖z‖ = Real.sqrt (x^2+y^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (x*x+y*y) = _
    congr 1; ring
  by_cases hz : z=0
  · have hx : x=0 := congrArg Complex.re hz
    have hy : y=0 := congrArg Complex.im hz
    subst x; subst y
    exact ⟨0, by simp [Real.pi_pos.le], by simp, by simp⟩
  · refine ⟨Complex.arg z, Complex.abs_arg_le_pi _, ?_, ?_⟩
    · rw [← hn, Complex.cos_arg hz]
      have hp : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      change x = ‖z‖*(x/‖z‖)
      field_simp
    · rw [← hn, Complex.sin_arg]
      have hp : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      change y = ‖z‖*(y/‖z‖)
      field_simp

/-- Bounded, exact Euler angle decomposition into three actual one-parameter
left rotations. In particular every configuration difference has a path of
three such segments, with no numerical decomposition or measurable selection. -/
theorem euler_three (u : SU2) :
    ∃ a b c : ℝ, |a| ≤ Real.pi ∧ |b| ≤ Real.pi ∧ |c| ≤ Real.pi ∧
      u = rotPath 0 a * rotPath 1 b * rotPath 0 c := by
  let r := Real.sqrt (u.1 0^2+u.1 1^2)
  let s := Real.sqrt (u.1 2^2+u.1 3^2)
  obtain ⟨θ,hθ,hx,hy⟩ := circle_polar (u.1 0) (u.1 1)
  obtain ⟨φ,hφ,hz,hw⟩ := circle_polar (u.1 2) (u.1 3)
  change u.1 0 = r*Real.cos θ at hx
  change u.1 1 = r*Real.sin θ at hy
  change u.1 2 = s*Real.cos φ at hz
  change u.1 3 = s*Real.sin φ at hw
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r^2 = u.1 0^2+u.1 1^2 := Real.sq_sqrt (by positivity)
  have hs2 : s^2 = u.1 2^2+u.1 3^2 := Real.sq_sqrt (by positivity)
  have hunit := u.2
  have hsum : r^2+s^2=1 := by linarith
  have hr1 : r ≤ 1 := by nlinarith
  let a := (θ+φ)/2
  let b := Real.arccos r
  let c := (θ-φ)/2
  have hab : a+c=θ := by dsimp [a,c]; ring
  have hac : a-c=φ := by dsimp [a,c]; ring
  have hcos : Real.cos b = r := Real.cos_arccos (by linarith) hr1
  have hsin : Real.sin b = s := by
    unfold b
    rw [Real.sin_arccos, show 1-r^2=s^2 by linarith, Real.sqrt_sq hs0]
  have hθ' := abs_le.mp hθ
  have hφ' := abs_le.mp hφ
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · exact abs_le.mpr ⟨by dsimp [a]; linarith [hθ'.1,hφ'.1],
      by dsimp [a]; linarith [hθ'.2,hφ'.2]⟩
  · rw [abs_of_nonneg (Real.arccos_nonneg r)]
    exact Real.arccos_le_pi r
  · exact abs_le.mpr ⟨by dsimp [c]; linarith [hθ'.1,hφ'.2],
      by dsimp [c]; linarith [hθ'.2,hφ'.1]⟩
  · have hcos1 : Real.cos (a+c) = Real.cos θ := congrArg Real.cos hab
    have hsin1 : Real.sin (a+c) = Real.sin θ := congrArg Real.sin hab
    have hcos2 : Real.cos (a-c) = Real.cos φ := congrArg Real.cos hac
    have hsin2 : Real.sin (a-c) = Real.sin φ := congrArg Real.sin hac
    apply Subtype.ext; funext j
    change u.1 j = SU2.qmul (SU2.qmul (rotPath 0 a).1 (rotPath 1 b).1) (rotPath 0 c).1 j
    fin_cases j
    · change u.1 0 = SU2.qmul (SU2.qmul (rotPath 0 a).1 (rotPath 1 b).1) (rotPath 0 c).1 0
      rw [hx,← hcos1,← hcos]; simp [rotPath,SU2.qmul,Real.cos_add]; ring
    · change u.1 1 = SU2.qmul (SU2.qmul (rotPath 0 a).1 (rotPath 1 b).1) (rotPath 0 c).1 1
      rw [hy,← hsin1,← hcos]; simp [rotPath,SU2.qmul,Real.sin_add]; ring
    · change u.1 2 = SU2.qmul (SU2.qmul (rotPath 0 a).1 (rotPath 1 b).1) (rotPath 0 c).1 2
      rw [hz,← hcos2,← hsin]; simp [rotPath,SU2.qmul,Real.cos_sub]; ring
    · change u.1 3 = SU2.qmul (SU2.qmul (rotPath 0 a).1 (rotPath 1 b).1) (rotPath 0 c).1 3
      rw [hw,← hsin2,← hsin]; simp [rotPath,SU2.qmul,Real.sin_sub]; ring


private theorem rot_add (i : Fin 3) (t s : ℝ) :
    rotPath i (t+s)=rotPath i s*rotPath i t := by
  apply Subtype.ext; funext j
  change (rotPath i (t+s)).1 j=SU2.qmul (rotPath i s).1 (rotPath i t).1 j
  fin_cases i <;> fin_cases j <;> simp [rotPath,SU2.qmul,Real.cos_add,Real.sin_add] <;> ring

private theorem rot_zero (i : Fin 3) : rotPath i 0 = 1 := by
  apply Subtype.ext; funext j
  change (rotPath i 0).1 j = SU2.qone j
  fin_cases i <;> fin_cases j <;> simp [rotPath,SU2.qone]

theorem rot_continuous (i : Fin 3) : Continuous (rotPath i) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem cont_haar_integrable {f : SU2 → ℝ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The scalar Cauchy inequality on an actual bounded interval, from a square. -/
theorem square_interval (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, q s)^2 ≤ t*(∫ s in (0:ℝ)..t, q s^2) := by
  let A := ∫ s in (0:ℝ)..t, q s
  let B := ∫ s in (0:ℝ)..t, q s^2
  have hquad (z : ℝ) : 0 ≤ t*(z*z)+2*A*z+B := by
    have hh := intervalIntegral.integral_nonneg (μ := volume) ht (f := fun s => (z+q s)^2)
      (fun s _ => sq_nonneg _)
    have hfun : (fun s => (z+q s)^2) = fun s => (z*z)+(2*z)*q s+q s^2 := by funext s; ring
    rw [hfun, intervalIntegral.integral_add (f := fun s : ℝ => z*z+(2*z)*q s) (g := fun s => q s^2)
      ((continuous_const.add (continuous_const.mul hq)).intervalIntegrable _ _)
      ((hq.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun _ : ℝ => z*z) (g := fun s => (2*z)*q s)
      (continuous_const.intervalIntegrable 0 t) ((continuous_const.mul hq).intervalIntegrable 0 t),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hh
    simp only [sub_zero, smul_eq_mul] at hh
    change 0 ≤ t*(z*z)+2*A*z+B
    dsimp [A,B]
    nlinarith
  have h := discrim_le_zero hquad
  unfold discrim at h
  change A^2 ≤ t*B
  nlinarith

/-- True derivative along an entire fixed-axis path follows from the actual
derivative at identity by the group law. -/
theorem path_hasDeriv (i : Fin 3) (f g : SU2 → ℝ)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (rotPath i t*u)) (g u) 0)
    (u : SU2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (rotPath i s*u)) (g (rotPath i t*u)) t := by
  have hst : HasDerivAt (fun s : ℝ => s-t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  have h0 : HasDerivAt (fun s : ℝ => f (rotPath i s*(rotPath i t*u))) (g (rotPath i t*u)) (t-t) := by
    simpa only [sub_self] using hd (rotPath i t*u)
  have hh := HasDerivAt.comp (h₂ := fun s : ℝ => f (rotPath i s*(rotPath i t*u))) (h := fun s : ℝ => s-t) t h0 hst
  have heq : (fun s : ℝ => f (rotPath i (s-t)*(rotPath i t*u))) =
      fun s => f (rotPath i s*u) := by
    funext s
    rw [← mul_assoc, ← rot_add, add_sub_cancel]
  simpa only [Function.comp_def, mul_one, heq] using hh

theorem path_pointwise_sq (i : Fin 3) (f g : SU2 → ℝ)
    (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (rotPath i t*u)) (g u) 0)
    (u : SU2) (t : ℝ) (ht : 0 ≤ t) :
    (f (rotPath i t*u)-f u)^2 ≤ t*(∫ s in (0:ℝ)..t, g (rotPath i s*u)^2) := by
  have hc : Continuous (fun s : ℝ => g (rotPath i s*u)) :=
    hg.comp ((rot_continuous i).mul continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => path_hasDeriv i f g hd u s) (hc.intervalIntegrable 0 t)
  rw [rot_zero,one_mul] at hFTC
  rw [← hFTC]
  exact square_interval _ hc t ht

/-- Uniform integrated path cost at positive time. Haar measure is preserved
at every point of the path, hence the bound uses genuine integrated energy. -/
theorem step_sq_pos (i : Fin 3) (f g : SU2 → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (rotPath i t*u)) (g u) 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ u : SU2, (f (rotPath i t*u)-f u)^2 ∂su2Haar) ≤
      t^2*(∫ u : SU2, g u^2 ∂su2Haar) := by
  have hc : Continuous (fun z : ℝ × SU2 => g (rotPath i z.1*z.2)^2) :=
    (hg.comp (((rot_continuous i).comp continuous_fst).mul continuous_snd)).pow 2
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 t)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,uIoc_of_le ht,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hg.pow 2).continuousOn
  have hi : Integrable (fun z : ℝ × SU2 => g (rotPath i z.1*z.2)^2)
      ((volume.restrict (Set.uIoc 0 t)).prod su2Haar) :=
    Integrable.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun z => hC _ (mem_univ _))
  have hi' := hi.integral_prod_right
  rw [uIoc_of_le ht] at hi'
  have hI : Integrable (fun u : SU2 => ∫ s in (0:ℝ)..t, g (rotPath i s*u)^2) su2Haar := by
    simpa only [intervalIntegral.integral_of_le ht] using hi'
  have hh := integral_mono
    (cont_haar_integrable (((hf.comp (continuous_const.mul continuous_id)).sub hf).pow 2))
    (hI.const_mul t) (fun u => path_pointwise_sq i f g hg hd u t ht)
  rw [integral_const_mul, ← intervalIntegral_integral_swap hi] at hh
  simp_rw [integral_su2Haar_mul_left (f := fun u => g u^2)] at hh
  rw [intervalIntegral.integral_const] at hh
  simp only [sub_zero,smul_eq_mul] at hh
  change (∫ u : SU2, (f (rotPath i t*u)-f u)^2 ∂su2Haar) ≤
    t*(t*(∫ u : SU2, g u^2 ∂su2Haar)) at hh
  nlinarith

theorem step_sq (i : Fin 3) (f g : SU2 → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (rotPath i t*u)) (g u) 0)
    (t : ℝ) :
    (∫ u : SU2, (f (rotPath i t*u)-f u)^2 ∂su2Haar) ≤
      t^2*(∫ u : SU2, g u^2 ∂su2Haar) := by
  by_cases ht : 0 ≤ t
  · exact step_sq_pos i f g hf hg hd t ht
  · have hh := step_sq_pos i f g hf hg hd (-t) (by linarith)
    have heq : (∫ u : SU2, (f (rotPath i t*u)-f u)^2 ∂su2Haar) =
        ∫ u : SU2, (f (rotPath i (-t)*u)-f u)^2 ∂su2Haar := by
      rw [← integral_su2Haar_mul_left (rotPath i (-t)) (fun u => (f (rotPath i t*u)-f u)^2)]
      have hfun : (fun u : SU2 => (f (rotPath i t*(rotPath i (-t)*u))-f (rotPath i (-t)*u))^2) =
          fun u => (f (rotPath i (-t)*u)-f u)^2 := by
        funext u
        rw [← mul_assoc, ← rot_add, neg_add_cancel, rot_zero,one_mul]
        ring
      rw [hfun]
    rw [heq]
    simpa [sq] using hh


def axisEnergy (g : Fin 3 → SU2 → ℝ) : ℝ :=
  ∑ i, ∫ u : SU2, (g i u)^2 ∂su2Haar

/-- Every Haar translation is controlled by the true three-axis Dirichlet form.
The constant is not claimed sharp. -/
theorem translate_sq (f : SU2 → ℝ) (g : Fin 3 → SU2 → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (rotPath i t*u)) (g i u) 0) (v : SU2) :
    (∫ u : SU2, (f (v*u)-f u)^2 ∂su2Haar) ≤
      6*Real.pi^2*axisEnergy g := by
  obtain ⟨a,b,c,ha,hb,hc,hv⟩ := euler_three v
  let R := rotPath 0 a
  let S := rotPath 1 b
  let T := rotPath 0 c
  let d1 (u : SU2) := f (R*(S*(T*u)))-f (S*(T*u))
  let d2 (u : SU2) := f (S*(T*u))-f (T*u)
  let d3 (u : SU2) := f (T*u)-f u
  have hpt (u : SU2) : (f (v*u)-f u)^2 ≤ 3*(d1 u^2+d2 u^2+d3 u^2) := by
    have hsum : f (v*u)-f u = d1 u+d2 u+d3 u := by
      rw [hv]
      dsimp [d1,d2,d3,R,S,T]
      simp only [mul_assoc]
      ring
    rw [hsum]
    nlinarith [sq_nonneg (d1 u-d2 u),sq_nonneg (d2 u-d3 u),sq_nonneg (d1 u-d3 u)]
  have hd1 : Continuous d1 := by unfold d1; fun_prop
  have hd2 : Continuous d2 := by unfold d2; fun_prop
  have hd3 : Continuous d3 := by unfold d3; fun_prop
  have hmono := integral_mono
    (cont_haar_integrable (((hf.comp (continuous_const.mul continuous_id)).sub hf).pow 2))
    (cont_haar_integrable (continuous_const.mul (((hd1.pow 2).add (hd2.pow 2)).add (hd3.pow 2))))
    hpt
  change (∫ u : SU2, (f (v*u)-f u)^2 ∂su2Haar) ≤
      ∫ u : SU2, 3*(d1 u^2+d2 u^2+d3 u^2) ∂su2Haar at hmono
  rw [integral_const_mul, integral_add (f := fun u => d1 u^2+d2 u^2) (g := fun u => d3 u^2)
    ((cont_haar_integrable (hd1.pow 2)).add (cont_haar_integrable (hd2.pow 2))) (cont_haar_integrable (hd3.pow 2)),
    integral_add (f := fun u => d1 u^2) (g := fun u => d2 u^2)
      (cont_haar_integrable (hd1.pow 2)) (cont_haar_integrable (hd2.pow 2))] at hmono
  have he1 : (∫ u : SU2, d1 u^2 ∂su2Haar) =
      ∫ u : SU2, (f (R*u)-f u)^2 ∂su2Haar := by
    have hfun : (fun u : SU2 => d1 u^2) =
      fun u => (f (R*((S*T)*u))-f ((S*T)*u))^2 := by funext u; simp [d1,mul_assoc]
    rw [hfun, integral_su2Haar_mul_left (S*T) (fun u => (f (R*u)-f u)^2)]
  have he2 : (∫ u : SU2, d2 u^2 ∂su2Haar) =
      ∫ u : SU2, (f (S*u)-f u)^2 ∂su2Haar := by
    exact integral_su2Haar_mul_left T (fun u => (f (S*u)-f u)^2)
  have he3 : (∫ u : SU2, d3 u^2 ∂su2Haar) =
      ∫ u : SU2, (f (T*u)-f u)^2 ∂su2Haar := rfl
  rw [he1,he2,he3] at hmono
  have h1 := step_sq 0 f (g 0) hf (hg 0) (hd 0) a
  have h2 := step_sq 1 f (g 1) hf (hg 1) (hd 1) b
  have h3 := step_sq 0 f (g 0) hf (hg 0) (hd 0) c
  change (∫ u : SU2, (f (R*u)-f u)^2 ∂su2Haar) ≤ _ at h1
  change (∫ u : SU2, (f (S*u)-f u)^2 ∂su2Haar) ≤ _ at h2
  change (∫ u : SU2, (f (T*u)-f u)^2 ∂su2Haar) ≤ _ at h3
  have hE (i : Fin 3) : 0 ≤ ∫ u : SU2, g i u^2 ∂su2Haar := integral_nonneg fun _ => sq_nonneg _
  have hA : a^2 ≤ Real.pi^2 := by
    have hh := abs_le.mp ha
    nlinarith
  have hB : b^2 ≤ Real.pi^2 := by
    have hh := abs_le.mp hb
    nlinarith
  have hC : c^2 ≤ Real.pi^2 := by
    have hh := abs_le.mp hc
    nlinarith
  have hh1 := mul_le_mul_of_nonneg_right hA (hE 0)
  have hh2 := mul_le_mul_of_nonneg_right hB (hE 1)
  have hh3 := mul_le_mul_of_nonneg_right hC (hE 0)
  unfold axisEnergy
  simp [Fin.sum_univ_succ]
  have h0 := mul_nonneg (sq_nonneg Real.pi) (hE 1)
  have h4 := mul_nonneg (sq_nonneg Real.pi) (hE 2)
  nlinarith

/-- Non-sharp but entirely analytic Haar Poincaré inequality on genuine
smooth SU(2) functions, with no imported spectral-gap assertion. -/
theorem haar_poincare (f : SU2 → ℝ) (g : Fin 3 → SU2 → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (rotPath i t*u)) (g i u) 0) :
    (∫ u : SU2, (f u-∫ v : SU2, f v ∂su2Haar)^2 ∂su2Haar) ≤
      3*Real.pi^2*axisEnergy g := by
  let A := ∫ u : SU2, f u ∂su2Haar
  let B := ∫ u : SU2, f u^2 ∂su2Haar
  have hc : Continuous (fun z : SU2×SU2 => (f (z.1*z.2)-f z.2)^2) :=
    ((hf.comp (continuous_fst.mul continuous_snd)).sub (hf.comp continuous_snd)).pow 2
  have hi : Integrable (fun z : SU2×SU2 => (f (z.1*z.2)-f z.2)^2) (su2Haar.prod su2Haar) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono hi.integral_prod_left (integrable_const (6*Real.pi^2*axisEnergy g))
    (fun v => translate_sq f g hf hg hd v)
  change (∫ v : SU2, ∫ u : SU2, (f (v*u)-f u)^2 ∂su2Haar ∂su2Haar) ≤
    ∫ _ : SU2, 6*Real.pi^2*axisEnergy g ∂su2Haar at hh
  rw [integral_integral_swap hi] at hh
  have hswap (u : SU2) : (∫ v : SU2, (f (v*u)-f u)^2 ∂su2Haar) =
      ∫ v : SU2, (f v-f u)^2 ∂su2Haar :=
    integral_su2Haar_mul_right u (fun v => (f v-f u)^2)
  simp_rw [hswap] at hh
  rw [integral_const,probReal_univ,one_smul] at hh
  have hinner (u : SU2) : (∫ v : SU2, (f v-f u)^2 ∂su2Haar) =
      B-2*f u*A+f u^2 := by
    have hfun : (fun v : SU2 => (f v-f u)^2) =
        fun v => f v^2-(2*f u)*f v+f u^2 := by funext v; ring
    rw [hfun, integral_add (f := fun v => f v^2-(2*f u)*f v) (g := fun _ => f u^2)
      ((cont_haar_integrable (hf.pow 2)).sub ((cont_haar_integrable hf).const_mul _)) (integrable_const _),
      integral_sub (f := fun v => f v^2) (g := fun v => (2*f u)*f v)
      (cont_haar_integrable (hf.pow 2)) ((cont_haar_integrable hf).const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
  simp_rw [hinner] at hh
  have hdouble : (∫ u : SU2, B-2*f u*A+f u^2 ∂su2Haar)=2*(B-A^2) := by
    have hfun : (fun u : SU2 => B-2*f u*A+f u^2) = fun u => B-(2*A)*f u+f u^2 := by funext u; ring
    rw [hfun,integral_add (f := fun u => B-(2*A)*f u) (g := fun u => f u^2)
      ((integrable_const B).sub ((cont_haar_integrable hf).const_mul _)) (cont_haar_integrable (hf.pow 2)),
      integral_sub (f := fun _ => B) (g := fun u => (2*A)*f u)
      (integrable_const B) ((cont_haar_integrable hf).const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    change B-2*A*A+B=_
    ring
  rw [hdouble] at hh
  have hv : (∫ u : SU2, (f u-A)^2 ∂su2Haar) = B-A^2 := by
    have hfun : (fun u : SU2 => (f u-A)^2) = fun u => f u^2-(2*A)*f u+A^2 := by funext u; ring
    rw [hfun,integral_add (f := fun u => f u^2-(2*A)*f u) (g := fun _ => A^2)
      ((cont_haar_integrable (hf.pow 2)).sub ((cont_haar_integrable hf).const_mul _)) (integrable_const _),
      integral_sub (f := fun u => f u^2) (g := fun u => (2*A)*f u)
      (cont_haar_integrable (hf.pow 2)) ((cont_haar_integrable hf).const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    change B-2*A*A+A^2=_
    ring
  change (∫ u : SU2, (f u-A)^2 ∂su2Haar) ≤ _
  rw [hv]
  linarith

end YMMassGap.QuantumRigidity.SU2HaarPath
