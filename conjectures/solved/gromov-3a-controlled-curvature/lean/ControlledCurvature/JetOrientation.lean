module

public import ControlledCurvature.OrientationSlots
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Finset Gromov.LocalDecomp.Torus

def jetVector (F : Space → R 20) (x : Space) (c : Slot → ℝ) : R 20 :=
  (∑ i, c (.inl i) • fderiv ℝ F x (adapted x i)) +
    ∑ i, ∑ j, c (.inr s(i,j)) • second F x (adapted x i) (adapted x j)

def orientedJet (F : Space → R 20) (x : Space) : Module.End ℝ (Slot → ℝ) where
  toFun c i := jetVector F x c (slotOrder i)
  map_add' c b := by
    have he : jetVector F x (c+b) = jetVector F x c + jetVector F x b := by
      simp only [jetVector,Pi.add_apply,add_smul,sum_add_distrib]
      abel
    exact funext fun i => congrFun he _
  map_smul' t c := by
    have he : jetVector F x (t • c) = t • jetVector F x c := by
      simp only [jetVector,Pi.smul_apply,smul_eq_mul,smul_add,smul_sum,smul_smul]
    exact funext fun i => congrFun he _

def orientation (F : Space → R 20) (x : Space) : ℝ := LinearMap.det (orientedJet F x)

theorem orientation_nonzero {F : Space → R 20} {x : Space}
    (h : FreeAt (fun _ => flatMetric 20) F x) : orientation F x ≠ 0 := by
  rw [orientation,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot,
    injective_iff_map_eq_zero]
  intro c hc
  have he : jetVector F x c = 0 := by
    funext j
    obtain ⟨i,rfl⟩ := slotOrder.surjective j
    exact congrFun hc i
  let B : Square := Matrix.of fun i j => c (.inr s(i,j))
  have hs : Bᵀ = B := by
    ext i j
    exact congrArg (fun p => c (.inr p)) Sym2.eq_swap
  obtain ⟨hu,hb⟩ := adapted_independent h (fun i => c (.inl i)) B hs he
  funext r
  rcases r with i|p
  · exact congrFun hu i
  induction p using Sym2.ind with
  | mk i j => exact congrFun (congrFun hb i) j

lemma jet_continuous {F : Space → R 20} (h : ContDiff ℝ ∞ F) (c : Slot → ℝ) :
    Continuous (fun x => jetVector F x c) := by
  have hd := h.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  have he := hd.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  unfold jetVector second
  refine Continuous.add (continuous_finsetSum _ fun i _ => ?_)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  · exact (show Continuous (fun _ : Space => c (.inl i)) from continuous_const).smul (hd.continuous.clm_apply (adapted_continuous i))
  exact (show Continuous (fun _ : Space => c (.inr s(i,j))) from continuous_const).smul ((he.continuous.clm_apply
    (adapted_continuous i)).clm_apply (adapted_continuous j))

theorem orientation_continuous {F : Space → R 20} (h : ContDiff ℝ ∞ F) :
    Continuous (orientation F) := by
  unfold orientation
  simp only [← LinearMap.det_toMatrix']
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  simp only [LinearMap.toMatrix'_apply]
  exact (continuous_apply (slotOrder i)).comp (jet_continuous h (Pi.single j 1))

end Obstruction

end Gromov.Controlled
end
