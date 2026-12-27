module

public import SquareGap.Range.TripleAverage
public import SquareGap.FieldClasses

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
open scoped RealInnerProductSpace
open Layers
open Sheet (dot density)

def amplitude (h : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :=
  ∏ j ∈ univ.erase i, su2Mean (√(qnormSq (h j)))

def aggregateRate (b r m : ℝ) := (1 + 9/5 * m^2) * (b^2 / 4) * cap (max (r-b) 0)

def AggregateBound : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → b ≤ 13/20 →
    ∀ h : Fin 4 → Fin 4 → ℝ, (∀ i, √(qnormSq (h i)) ≤ 13/4) →
    ∀ i : Fin 4, ∀ F ∈ (layers (squareAction b h)).space {i},
      ⟪F,(layers (squareAction b h)).one⟫ = 0 →
      ‖(layers (squareAction b h)).P (others i) F‖^2 ≤
        aggregateRate b (√(qnormSq (h i))) (amplitude h i) * ‖F‖^2

end Results.YMSquareBound.Range.Ball
