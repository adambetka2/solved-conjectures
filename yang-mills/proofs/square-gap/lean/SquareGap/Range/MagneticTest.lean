module

public import SquareGap.Range.TrialProjection
public import SquareGap.Range.MultiplierOrder
public import SquareGap.Range.WilsonMean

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
abbrev Vertex := VertexRect 4 4 4
abbrev Edge := EdgeRect 4 4 4
abbrev Dir := Fin 3
abbrev gauge := gaugeHaar 4 4 4

def face (p : Vertex × Dir × Dir) (U : Site) :=
  SU2.normTrace (spPlaqHol U p.1 p.2.1 p.2.2)

def faces : Finset (Vertex × Dir × Dir) := univ ×ˢ spPlaqPairs

def magnetic (b : ℝ) (U : Site) := exp (b * spAction U)
def partition (b : ℝ) := ∫ U, magnetic b U ∂ν
def prob (b : ℝ) (U : Site) := magnetic b U / partition b
def probMean (b : ℝ) (f : Site → ℝ) := ∫ U, prob b U * f U ∂ν
def trial (b : ℝ) (U : Site) := √(prob b U)
def size (b : ℝ) := partition b * Sheet.single b ^ 192

def electric (b : ℝ) (X Y : Site) : ℝ :=
  ∫ g, ∏ e : Edge, Sheet.density b (X e) (gaugeAct g Y e) ∂gauge

def normRow (b : ℝ) (X : Site) := probMean b (electric b X)
def normMean (b : ℝ) := probMean b (normRow b)
def residual (b : ℝ) (X Y : Site) :=
  electric b X Y - normRow b X - normRow b Y + normMean b

def normCost (b : ℝ) :=
  probMean b (fun X => probMean b (fun Y => residual b X Y *
    probMean b (fun Z => electric b Y Z * residual b X Z)))

def MagneticBound : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → ∀ p ∈ faces, su2Mean b ≤ probMean b (face p)

def ElectricBound : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → 1 + 768 * (su2Mean b)^6 ≤ normMean b

def Normalization : Prop :=
  ∀ b : ℝ, (∫ U, trial b U ^ 2 ∂ν) = 1 ∧ moment b (trial b) = size b * normMean b ∧
    cost b (trial b) = size b ^ 3 * normCost b

def ElectricGap : Prop :=
  ∀ {b a_time : ℝ}, 0 ≤ b → 0 < a_time →
    normCost b ≤ 3 / 1000 * (1 + 768 * (su2Mean b)^6)^3 →
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 5760 ≤ n),
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n b) (wilsonPhysVac n n n b)
        (wilsonTopEig n n n b) a_time m

end Results.YMSquareBound.Range.Cubic
