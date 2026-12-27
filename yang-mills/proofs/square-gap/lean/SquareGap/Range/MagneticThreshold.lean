module

public import SquareGap.Range.QuadraticFloor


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
def FloorOrder : Prop := ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → squareFloor a ≤ squareFloor b

def CostThreshold : Prop :=
  (∀ {b : ℝ}, 3/2 ≤ b → 861/10000 ≤ 3/1000 * squareFloor b ^ 3) ∧
  (∀ {b : ℝ}, 11/5 ≤ b → 1617/10 ≤ 3/1000 * squareFloor b ^ 3)

end Results.YMSquareBound.Range.Cubic
