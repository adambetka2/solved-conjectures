module

public import ControlledCurvature.JetOrientation

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Finset

def Descends (F : Space → R 20) : Prop := ∀ n : Index, F ∘ motion n = F

variable {F : Space → R 20}

lemma Descends.first (h : Descends F) (hf : ContDiff ℝ ∞ F) (n : Index) (x v : Space) :
    fderiv ℝ F x v = fderiv ℝ F (motion n x) (slide n v) := by
  have he := ((hf.differentiable (by simp) _).hasFDerivAt.comp x (motion_deriv n x)).fderiv
  rw [h n] at he
  exact DFunLike.congr_fun he _

lemma Descends.second_eq (h : Descends F) (hf : ContDiff ℝ ∞ F)
    (n : Index) (x u v : Space) :
    second F x u v = second F (motion n x) (slide n u) (slide n v) := by
  let G (z : Space) := F (z + motion n 0)
  have hg : ContDiff ℝ ∞ G := hf.comp (contDiff_id.add contDiff_const)
  have hh : G ∘ slide n = F := by
    refine Eq.trans ?_ (h n)
    exact funext fun z => congrArg F (congrFun (motion_affine n) z).symm
  have he := (slide n).iteratedFDeriv_comp_right hg x (by simp : (2:ℕ) ≤ ∞)
  rw [hh] at he
  unfold G at he
  rw [iteratedFDeriv_comp_add_right,← show motion n x = slide n x + motion n 0 from
    congrFun (motion_affine n) x] at he
  have heq := DFunLike.congr_fun he ![u,v]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply,iteratedFDeriv_two_apply] at heq
  exact heq

lemma Descends.vector (h : Descends F) (hf : ContDiff ℝ ∞ F)
    (n : Index) (x : Space) (c : Slot → ℝ) :
    jetVector F x c = jetVector F (motion n x) (reflectSlots n c) := by
  unfold jetVector
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [h.first hf n,adapted_motion,map_smul,smul_smul,reflect_apply,mul_comm]
    rfl
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.second_eq hf n,adapted_motion,adapted_motion,reflect_apply]
  change c (.inr s(i,j)) • second F (motion n x) _ _ =
    (coeffSign (sign n) s(i,j)*c (.inr s(i,j))) • _
  rw [mixed_sign,second,map_smul,map_smul]
  change c (.inr s(i,j)) • (reflection (sign n) j •
    (reflection (sign n) i • second F (motion n x) (adapted (motion n x) i) (adapted (motion n x) j))) =
    _ • second F (motion n x) (adapted (motion n x) i) (adapted (motion n x) j)
  rw [smul_smul,smul_smul]
  congr 1
  ring

theorem Descends.orientation_eq (h : Descends F) (hf : ContDiff ℝ ∞ F)
    (n : Index) (x : Space) : orientation F x = orientation F (motion n x) * sign n := by
  have he : orientedJet F x = (orientedJet F (motion n x)).comp (reflectSlots n) := by
    apply LinearMap.ext
    intro c
    exact funext fun i => congrFun (h.vector hf n x c) (slotOrder i)
  rw [orientation,he,LinearMap.det_comp,reflection_det]
  rfl

theorem Descends.nonzero (h : Descends F) (hf : ContDiff ℝ ∞ F) (n : Index) (x : Space)
    (hx : orientation F x ≠ 0) : orientation F (motion n x) ≠ 0 :=
  fun hz => hx ((h.orientation_eq hf n x).trans (by rw [hz,zero_mul]))

theorem Descends.opposite (h : Descends F) (hf : ContDiff ℝ ∞ F) (x : Space) :
    ∃ y, orientation F y = -orientation F x := by
  let n : Index := ![1,0,0,0,0]
  have hs : sign n = -1 := by norm_num [sign,n,parity]
  have he := h.orientation_eq hf n x
  rw [hs] at he
  exact ⟨motion n x,by linarith⟩

end Obstruction

end Gromov.Controlled
end
