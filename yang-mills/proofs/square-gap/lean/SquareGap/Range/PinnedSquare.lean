module

public import SquareGap.FrozenTime
public import SquareGap.Range.MeanBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound.Range

namespace Pin

def fields (r : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![0, fun j => r * e0Vec j, fun j => r * e0Vec j, 0]

def action (b r : ℝ) : Fun (Fin 4) := squareAction b (fields r)

def toll : Fin 4 → ℝ := ![113 / 800, 1 / 4, 1 / 4, 113 / 800]

def Obstruction : Prop := ¬HasLoss (action (87 / 100) (87 / 20)) toll

def PriceObstruction : Prop :=
  ∀ {β l₀ l₁ t₀ t₁ : ℝ}, 87 / 100 ≤ β → ¬Prices β l₀ l₁ t₀ t₁

end Pin

end Results.YMSquareBound.Range
