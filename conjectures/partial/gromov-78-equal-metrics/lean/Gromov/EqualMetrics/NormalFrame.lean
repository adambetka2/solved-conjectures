module

public import Gromov.EqualMetrics.UnitNormal

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

def tail (n : ℕ) : R (n+1) →L[ℝ] R n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

def frame (F : R n → R (n+1)) (x : R n) : R (n+1) →L[ℝ] R (n+1) :=
  (fderiv ℝ F x).comp (tail n) +
    (ContinuousLinearMap.proj (0 : Fin (n+1))).smulRight (normal F x)

lemma frame_apply (F : R n → R (n+1)) (x : R n) (z : R (n+1)) :
    frame F x z = fderiv ℝ F x (tail n z) + z 0 • normal F x := rfl

variable {F : R n → R (n+1)} {x : R n}

lemma frame_unit (hi : Function.Injective (fderiv ℝ F x)) : IsUnit (frame F x) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  suffices hi' : Function.Injective (frame F x) from
    ⟨hi', LinearMap.surjective_of_injective (f := (frame F x).toLinearMap) hi'⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  have he := congrArg (fun w => normal F x ⬝ᵥ w) hz
  simp only [frame_apply,dotProduct_add,perp,dotProduct_smul,unit hi,smul_eq_mul,mul_one,
    zero_add,dotProduct_zero] at he
  rw [frame_apply,he,zero_smul,add_zero] at hz
  have ht := hi (hz.trans (map_zero _).symm)
  funext i
  cases i using Fin.cases with
  | zero => exact he
  | succ j => exact congrFun ht j

lemma frame_diff (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x)) :
    Differentiable ℝ (frame F) := by
  have h := dframe hf
  have hc : Differentiable ℝ fun x => (fderiv ℝ F x).comp (tail n) :=
    h.clm_comp (differentiable_const _)
  have hn := normal_diff hf hi
  exact hc.add (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (R (n+1)) (R (n+1)))
    (ContinuousLinearMap.proj (0 : Fin (n+1)))).differentiable.comp hn)

lemma frame_coords (hi : Function.Injective (fderiv ℝ F x)) (z : R (n+1)) :
    ∃ (v : R n) (b : ℝ), z = fderiv ℝ F x v + b • normal F x := by
  obtain ⟨u,hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (frame_unit hi)).2 z
  exact ⟨tail n u,u 0,hu.symm⟩

lemma coords (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x)) :
    ∃ (y : R n → R n) (b : R n → ℝ), Differentiable ℝ y ∧ Differentiable ℝ b ∧
      ∀ x, F x = fderiv ℝ F x (y x) + b x • normal F x := by
  let z x := Ring.inverse (frame F x) (F x)
  have hz : Differentiable ℝ z := ((frame_diff hf hi).inverse
    (fun x => frame_unit (hi x))).clm_apply (hf.differentiable (by norm_num))
  refine ⟨fun x => tail n (z x),fun x => z x 0,(tail n).differentiable.comp hz,
    differentiable_pi.mp hz 0,fun x => ?_⟩
  change F x = (frame F x * Ring.inverse (frame F x)) (F x)
  rw [Ring.mul_inverse_cancel _ (frame_unit (hi x))]
  rfl

end Gromov.EqualMetrics.Normal
end
