module

public import FiniteGLR.BipolarStatement
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

def Smooth (f : Profile) : Prop := ContDiff ℝ ∞ (Function.uncurry f)

def dx (f : Profile) (t θ : ℝ) : ℝ := fderiv ℝ (Function.uncurry f) (t,θ) (1,0)

def dy (f : Profile) (t θ : ℝ) : ℝ := fderiv ℝ (Function.uncurry f) (t,θ) (0,1)

def gradSq (f : Profile) (t θ : ℝ) : ℝ := dx f t θ ^ 2 + dy f t θ ^ 2

def Joint (f : Profile) := Continuous (Function.uncurry f)

variable {f g : Profile} {T : ℝ}

theorem smooth_dx (hf : Smooth f) (t θ : ℝ) :
    HasDerivAt (fun s => f s θ) (dx f t θ) t := by
  have h : HasDerivAt (fun s => (s,θ)) ((1,0) : ℝ × ℝ) t := by
    simpa using (((hasDerivAt_id' t).hasFDerivAt.prodMk
      (hasDerivAt_const t θ).hasFDerivAt).hasDerivAt)
  exact ((ContDiff.differentiable hf (by simp) (t,θ)).hasFDerivAt).comp_hasDerivAt
    (f := fun s => (s,θ)) t h

theorem smooth_dy (hf : Smooth f) (t θ : ℝ) : HasDerivAt (f t) (dy f t θ) θ := by
  have h : HasDerivAt (fun s => (t,s)) ((0,1) : ℝ × ℝ) θ := by
    simpa using (((hasDerivAt_const θ t).hasFDerivAt.prodMk
      (hasDerivAt_id' θ).hasFDerivAt).hasDerivAt)
  exact ((ContDiff.differentiable hf (by simp) (t,θ)).hasFDerivAt).comp_hasDerivAt
    (f := fun s => (t,s)) θ h

theorem joint_dx (hf : Smooth f) : Joint (dx f) :=
  (ContDiff.continuous_fderiv hf (by simp)).clm_apply continuous_const

theorem joint_dy (hf : Smooth f) : Joint (dy f) :=
  (ContDiff.continuous_fderiv hf (by simp)).clm_apply continuous_const

theorem joint_gradSq (hf : Smooth f) : Joint (gradSq f) := by
  have hx : Continuous (Function.uncurry (dx f)) := joint_dx hf
  have hy : Continuous (Function.uncurry (dy f)) := joint_dy hf
  simpa only [Joint, Function.uncurry_def, gradSq, Pi.pow_def, Pi.add_def] using
    (hx.pow 2).add (hy.pow 2)

theorem Joint.left (hf : Joint f) (θ : ℝ) : Continuous (fun t => f t θ) :=
  Continuous.comp hf (continuous_id.prodMk continuous_const)

theorem Joint.inner (hf : Joint f) (T : ℝ) :
    Continuous (fun θ => ∫ t in -T..T, f t θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ t => f t θ) (Continuous.comp hf continuous_swap) _ _

theorem box_add (T : ℝ) (hf : Joint f) (hg : Joint g) :
    box T (fun t θ => f t θ + g t θ) = box T f + box T g := by
  unfold box
  simp_rw [fun θ => intervalIntegral.integral_add (f := fun t => f t θ) (g := fun t => g t θ)
    ((hf.left θ).intervalIntegrable (μ := volume) (-T) T) ((hg.left θ).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add ((hf.inner T).intervalIntegrable _ _)
    ((hg.inner T).intervalIntegrable _ _)]

theorem box_mul (T c : ℝ) (f : Profile) :
    box T (fun t θ => c * f t θ) = c * box T f := by
  simp only [box, intervalIntegral.integral_const_mul]

theorem box_mono (hT : 0 ≤ T) (hf : Joint f) (hg : Joint g)
    (h : ∀ t ∈ Icc (-T) T, ∀ θ ∈ Icc (-π) π, f t θ ≤ g t θ) :
    box T f ≤ box T g := by
  refine intervalIntegral.integral_mono_on (neg_le_self pi_pos.le)
    ((hf.inner T).intervalIntegrable _ _) ((hg.inner T).intervalIntegrable _ _) ?_
  intro θ hθ
  exact intervalIntegral.integral_mono_on (neg_le_self hT) ((hf.left θ).intervalIntegrable _ _)
    ((hg.left θ).intervalIntegrable _ _) (fun t ht => h t ht θ hθ)

theorem zero_gradSq {t θ c : ℝ}
    (h : Function.uncurry f =ᶠ[𝓝 (t,θ)] fun _ => c) : gradSq f t θ = 0 := by
  simp [gradSq, dx, dy, h.fderiv_eq]

theorem gradSq_nonneg (f : Profile) (t θ : ℝ) : 0 ≤ gradSq f t θ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem pi_one : 1 < π := by linarith [Real.pi_gt_three]

def Small (f : Profile) : Prop := ∀ t θ, 1 / 2 < max |t| |θ| → f t θ = 0

def Flat (f : Profile) (c : ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧
  ∀ t θ, max |t| |θ| < ε → f t θ = c

theorem Small.eventually (hf : Small f) {t θ : ℝ} (h : 1 / 2 < max |t| |θ|) :
    Function.uncurry f =ᶠ[𝓝 (t,θ)] fun _ => 0 := by
  have hc : Continuous (fun x : ℝ × ℝ => max |x.1| |x.2|) := continuous_fst.abs.max continuous_snd.abs
  exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun x hx => hf x.1 x.2 hx

theorem Small.grad (hf : Small f) : Small (gradSq f) :=
  fun _ _ h => zero_gradSq (hf.eventually h)

theorem integral_all {v : ℝ → ℝ} (h : ∀ t, 1 / 2 < |t| → v t = 0) (hT : 1 ≤ T) :
    (∫ t in -T..T, v t) = ∫ t : ℝ, v t := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  have hh : |t| ≤ 1 / 2 := le_of_not_gt (fun hn => ht (h _ hn))
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  exact ⟨by linarith, by linarith⟩

theorem Small.rectangle (hf : Small f) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (∫ θ in -B..B, ∫ t in -A..A, f t θ) = ∫ θ : ℝ, ∫ t : ℝ, f t θ := by
  have hi (θ : ℝ) : (∫ t in -A..A, f t θ) = ∫ t : ℝ, f t θ :=
    integral_all (fun t ht => hf t θ (ht.trans_le (le_max_left _ _))) hA
  simp_rw [hi]
  apply integral_all _ hB
  intro θ hθ
  simp [fun t => hf t θ (hθ.trans_le (le_max_right _ _))]

def shrink (r : ℝ) (f : Profile) : Profile := fun t θ => f (t / r) (θ / r)

theorem smooth_shrink (hf : Smooth f) (r : ℝ) : Smooth (shrink r f) := by
  exact ContDiff.comp hf (f := fun x : ℝ × ℝ => (x.1 / r,x.2 / r))
    ((contDiff_fst.div_const _).prodMk (contDiff_snd.div_const _))

theorem grad_shrink (hf : Smooth f) (r t θ : ℝ) :
    gradSq (shrink r f) t θ = (1 / r ^ 2) * gradSq f (t / r) (θ / r) := by
  have hx := (smooth_dx hf (t / r) (θ / r)).comp (h := fun s => s / r) t
    ((hasDerivAt_id' t).div_const r)
  have hy := (smooth_dy hf (t / r) (θ / r)).comp (h := fun s => s / r) θ
    ((hasDerivAt_id' θ).div_const r)
  have h₁ := (smooth_dx (smooth_shrink hf r) t θ).unique hx
  have h₂ := (smooth_dy (smooth_shrink hf r) t θ).unique hy
  rw [gradSq, gradSq, h₁,h₂]
  ring

theorem shrink_energy (hf : Smooth f) (hs : Small f) {r : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1) (hT : 1 ≤ T) : box T (gradSq (shrink r f)) = box 1 (gradSq f) := by
  have hx (θ : ℝ) : (∫ t in -T..T, gradSq f (t / r) (θ / r)) =
      r * (∫ t in -(T / r)..T / r, gradSq f t (θ / r)) := by
    simpa only [smul_eq_mul, neg_div] using intervalIntegral.integral_comp_div
      (a := -T) (b := T) (fun t => gradSq f t (θ / r)) hr.ne'
  have hy := intervalIntegral.integral_comp_div (a := -π) (b := π)
    (fun θ => ∫ t in -(T / r)..T / r, gradSq f t θ) hr.ne'
  rw [neg_div,smul_eq_mul] at hy
  unfold box
  simp_rw [grad_shrink hf, intervalIntegral.integral_const_mul, hx]
  rw [intervalIntegral.integral_const_mul, hy, hs.grad.rectangle
    ((one_le_div hr).mpr (hr₁.trans hT)) ((one_le_div hr).mpr (hr₁.trans pi_one.le)),
    hs.grad.rectangle le_rfl pi_one.le]
  field_simp

end FiniteGLR.Collar.Bipolar
end
