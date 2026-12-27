module

public import SquareGap.Range.ElectricMean
public import SquareGap.Range.CharacterKernel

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
def centeredSquare (X : Site) : ℝ := spAction X ^ 2 - 48

def inverseCost (b : ℝ) : ℝ :=
  let u := su2Mean b
  let v := su2WilsonRatio b 2
  12 / v^4 + 4296 / u^8 + 72 / u^6 + 216 / (u^6 * v)

def squareFloor (b : ℝ) : ℝ :=
  1 + 768 * su2Mean b ^ 6 + (max ((192 * su2Mean b)^2 - 48) 0)^2 / inverseCost b

def ActionMoments : Prop :=
  (∫ U : Site, spAction U ^ 3 ∂ν) = 0 ∧ (∫ U : Site, spAction U ^ 4 ∂ν) = 6900

def SquareInverse : Prop :=
  ∀ {b : ℝ}, 0 < b → ∃ w : Site → ℝ, Continuous w ∧
    (∀ g U, w (gaugeAct g U) = w U) ∧ through b w = centeredSquare ∧
    (∫ U : Site, w U * centeredSquare U ∂ν) = inverseCost b

def SquareFloor : Prop := ∀ {b : ℝ}, 0 ≤ b → squareFloor b ≤ normMean b

def SquareCriterion : Prop :=
  ∀ {b a_time : ℝ}, 0 ≤ b → 0 < a_time →
    normCost b ≤ 3 / 1000 * (squareFloor b)^3 →
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 5760 ≤ n),
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n b) (wilsonPhysVac n n n b)
        (wilsonTopEig n n n b) a_time m

end Results.YMSquareBound.Range.Cubic
