module

public import SquareGap.Range.SliceSymmetry


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
abbrev Cell := Fin 4 × Fin 4
abbrev Walls := Cell × Bool
abbrev Slab := Cell × Fin 5
abbrev Half := Slab → SU2
abbrev Gates := Walls → SU2

def tag : Edge → Walls ⊕ Slab ⊕ Slab
  | ((i,j,0),0) => .inr (.inl ((i,j),0))
  | ((i,j,0),1) => .inr (.inl ((i,j),1))
  | ((i,j,0),2) => .inr (.inl ((i,j),4))
  | ((i,j,1),0) => .inr (.inl ((i,j),2))
  | ((i,j,1),1) => .inr (.inl ((i,j),3))
  | ((i,j,1),2) => .inl ((i,j),false)
  | ((i,j,2),0) => .inr (.inr ((i,j),2))
  | ((i,j,2),1) => .inr (.inr ((i,j),3))
  | ((i,j,2),2) => .inr (.inr ((i,j),4))
  | ((i,j,3),0) => .inr (.inr ((i,j),0))
  | ((i,j,3),1) => .inr (.inr ((i,j),1))
  | ((i,j,3),2) => .inl ((i,j),true)

def place : Walls ⊕ Slab ⊕ Slab → Edge
  | .inl ((i,j),false) => ((i,j,1),2)
  | .inl ((i,j),true) => ((i,j,3),2)
  | .inr (.inl ((i,j),0)) => ((i,j,0),0)
  | .inr (.inl ((i,j),1)) => ((i,j,0),1)
  | .inr (.inl ((i,j),2)) => ((i,j,1),0)
  | .inr (.inl ((i,j),3)) => ((i,j,1),1)
  | .inr (.inl ((i,j),4)) => ((i,j,0),2)
  | .inr (.inr ((i,j),0)) => ((i,j,3),0)
  | .inr (.inr ((i,j),1)) => ((i,j,3),1)
  | .inr (.inr ((i,j),2)) => ((i,j,2),0)
  | .inr (.inr ((i,j),3)) => ((i,j,2),1)
  | .inr (.inr ((i,j),4)) => ((i,j,2),2)

def slabSplit : Walls ⊕ Slab ⊕ Slab ≃ Edge where
  toFun := place
  invFun := tag
  left_inv := by
    rintro (⟨c,u⟩|⟨c,k⟩|⟨c,k⟩)
    · cases u <;> rfl
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨i,j,k⟩,d⟩
    fin_cases k <;> fin_cases d <;> rfl

def join (g : Gates) (X Y : Half) : Site := fun e => Sum.elim g (Sum.elim X Y) (tag e)

lemma join_cont (g : Gates) :
    Continuous (fun p : Half × Half => join g p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold join
  cases tag e with
  | inl a => exact continuous_const
  | inr a =>
    cases a with
    | inl x => exact (continuous_apply x).comp continuous_fst
    | inr y => exact (continuous_apply y).comp continuous_snd

lemma integral_join {F : Site → ℝ} (h : Continuous F) :
    (∫ U, F U ∂ν) =
      ∫ g, ∫ X, ∫ Y, F (join g X Y) ∂piHaar Slab ∂piHaar Slab ∂piHaar Walls := by
  rw [ν,spaceHaar,RigidityStep.integral_piHaar_split slabSplit h]
  apply integral_congr_ae
  filter_upwards with g
  have hc : Continuous (fun M : Slab ⊕ Slab → SU2 =>
      F (fun e => Sum.elim g M (tag e))) := by
    refine h.comp (continuous_pi fun e => ?_)
    cases tag e with
    | inl a => exact continuous_const
    | inr a => exact continuous_apply _
  exact RigidityStep.integral_piHaar_split (Equiv.refl _) hc

end Results.YMSquareBound.Range.Cubic
