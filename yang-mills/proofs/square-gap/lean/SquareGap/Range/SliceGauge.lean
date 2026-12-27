module

public import SquareGap.Range.SliceSplit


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
attribute [local instance] piHaar_isProbabilityMeasure

def align (g : Gates) : Vertex → SU2
  | (_,_,0) => 1
  | (_,_,1) => 1
  | (x,y,2) => g ((x,y),false)
  | (x,y,3) => (g ((x,y),true))⁻¹

def leftSide (g : Gates) (i : Slab) := align g (place (.inr (.inr i))).1

def rightSide (g : Gates) (i : Slab) :=
  let e := place (.inr (.inr i))
  (align g (stepVertexRect e.1 e.2))⁻¹

lemma align_eq (g : Gates) (X Y : Half) :
    gaugeAct (align g) (join g X Y) =
      join 1 X (piMulEquiv (leftSide g) (rightSide g) Y) := by
  funext e
  obtain ⟨⟨x,y,z⟩,d⟩ := e
  fin_cases z <;> fin_cases d <;>
    first | rfl | simp [gaugeAct,stepVertexRect,join,tag,Sum.elim,align,finSuccMod]

def reverseHalf : Half ≃ᵐ Half := piInvOnEquiv (fun i : Slab => i.2 = 4)
def glued (p : Half × Half) := join 1 p.1 (reverseHalf p.2)

lemma reversed : MeasurePreserving reverseHalf (piHaar Slab) (piHaar Slab) :=
  measurePreserving_piHaar_invOn _

lemma reverse_cont : Continuous reverseHalf := by
  refine continuous_pi fun e => ?_
  have q : Continuous (fun X : Half => X e) := continuous_apply e
  by_cases h : e.2 = 4
  · simpa [reverseHalf,piInvOnEquiv,h] using
      q.inv
  simpa [reverseHalf,piInvOnEquiv,h] using q

lemma glued_cont : Continuous glued :=
  (join_cont 1).comp (continuous_fst.prodMk (reverse_cont.comp continuous_snd))

instance slab_sigma : SigmaFinite (piHaar Slab) := by infer_instance

abbrev pairLaw := (piHaar Slab).prod (piHaar Slab)

lemma reflection {F : Site → ℝ} (h : Continuous F)
    (inv : ∀ (g : GaugeRect 4 4 4) X, F (gaugeAct g X) = F X) :
    (∫ U, F U ∂ν) = ∫ p, F (glued p) ∂pairLaw := by
  rw [integral_join h,pairLaw, integral_prod (fun p => F (glued p)) (ci (h.comp glued_cont))]
  rw [show (∫ X, ∫ Y, F (glued (X,Y)) ∂piHaar Slab ∂piHaar Slab) =
    ∫ _ : Gates, ∫ X, ∫ Y, F (glued (X,Y)) ∂piHaar Slab ∂piHaar Slab ∂piHaar Walls by simp]
  apply integral_congr_ae
  filter_upwards with g
  apply integral_congr_ae
  filter_upwards with X
  have integral : (∫ Y, F (join g X Y) ∂piHaar Slab) =
      ∫ Y, F (join 1 X Y) ∂piHaar Slab := by
    conv_lhs =>
      arg 2
      ext Y
      rw [← inv (align g),align_eq]
    exact (measurePreserving_piHaar_mul (leftSide g) (rightSide g)).integral_comp'
      (fun Y => F (join 1 X Y))
  exact integral.trans (reversed.integral_comp' (fun Y => F (join 1 X Y))).symm

end Results.YMSquareBound.Range.Cubic
