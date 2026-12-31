module

public import Fusion.Geometry.GradeSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}

def joint (d : ℝ) (f g : ℝ → ℝ) (x : ℝ) := f x+bentHinge 0 d (g x-f x)

theorem joint_level (hd : 0 < d) (f g : ℝ → ℝ) (x : ℝ) :
    max (f x) (g x) ≤ joint d f g x ∧ joint d f g x ≤ max (f x) (g x)+d := by
  have hl := (hinge_gap hd 0 (g x-f x)).1
  have hu := hinge_cap hd 0 (g x-f x)
  rw [sub_zero] at hl hu
  unfold joint
  rcases le_total (f x) (g x) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at hl hu
    rw [max_eq_right h]
    constructor <;> linarith
  rw [max_eq_right (sub_nonpos.mpr h)] at hl hu
  rw [max_eq_left h]
  constructor <;> linarith

theorem joint_rates (hf : O.residualTest f) (hg : O.residualTest g) (d x : ℝ) :
    deriv (joint d f g) x = deriv f x+
      deriv (bentHinge 0 d) (g x-f x)*(deriv g x-deriv f x) ∧
    deriv (deriv (joint d f g)) x = deriv (deriv f) x+
      (deriv (deriv (bentHinge 0 d)) (g x-f x)*(deriv g x-deriv f x)^2+
      deriv (bentHinge 0 d) (g x-f x)*(deriv (deriv g) x-deriv (deriv f) x)) := by
  let r := fun t => bentHinge 0 d (g t-f t)
  have hc : ContDiff ℝ 2 r := (hinge_smooth 0 d).comp (hg.smooth.sub hf.smooth)
  have hu := hf.smooth.differentiable (by decide)
  have hv := hg.smooth.differentiable (by decide)
  have hr := hc.differentiable (by decide)
  have hh := (deriv_smooth hf.smooth).differentiable one_ne_zero
  have hk := (deriv_smooth hg.smooth).differentiable one_ne_zero
  have he := composition_rates (hinge_smooth 0 d) (g := fun t => g t-f t)
    (d := fun t => deriv g t-deriv f t) (fun t => (hv t).hasDerivAt.sub (hu t).hasDerivAt)
    ((hk x).hasDerivAt.sub (hh x).hasDerivAt)
  have eq : deriv (joint d f g) = fun t => deriv f t+deriv r t :=
    funext fun t => deriv_fun_add (hu t) (hr t)
  rw [eq,deriv_fun_add (hh x) ((deriv_smooth hc).differentiable one_ne_zero x)]
  exact ⟨congrArg (deriv f x+·) he.1,congrArg (deriv (deriv f) x+·) he.2⟩

theorem joint_test (hf : O.residualTest f) (hg : O.residualTest g) (hd : 0 < d) :
    O.residualTest (joint d f g) := by
  refine ⟨hf.smooth.add ((hinge_smooth 0 d).comp (hg.smooth.sub hf.smooth)),?_,?_⟩
  · intro x hx
    obtain ⟨hl,hu,_⟩ := hinge_rates hd 0 (g x-f x)
    have h := sub_nonneg.mpr hu
    obtain ⟨ha,hb⟩ := abs_le.mp (hf.first x hx)
    obtain ⟨hc,he⟩ := abs_le.mp (hg.first x hx)
    rw [(joint_rates hf hg d x).1,abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ha h,mul_le_mul_of_nonneg_left hb h,
      mul_le_mul_of_nonneg_left hc hl,mul_le_mul_of_nonneg_left he hl]
  intro x hx
  obtain ⟨hl,hu,hn,_⟩ := hinge_rates hd 0 (g x-f x)
  rw [(joint_rates hf hg d x).2]
  linarith only [mul_nonneg hn (sq_nonneg (deriv g x-deriv f x)),
    mul_le_mul_of_nonneg_left (hf.second x hx) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hg.second x hx) hl]

end Fusion.Geometry.Optic
