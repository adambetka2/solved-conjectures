module

public import SquareGap.Range.MultiplierOrder
public import MassGap.Lattice.MassGapTransfer
public import MassGap.QuantumRigidity.WassersteinBessel
public import MassGap.Compensation.Dilation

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

def CharProjector : Prop :=
  ∀ (m n : ℕ) (x y : SU2),
    (∫ g, chebyshevU m (Sheet.dot g x) * chebyshevU n (Sheet.dot g y) ∂su2Haar) =
      if m = n then chebyshevU m (Sheet.dot x y) / ((m : ℝ) + 1) else 0

def CharSeries : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → ∀ x y : SU2,
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * su2WilsonRatio b n *
      chebyshevU n (Sheet.dot x y)) (Sheet.density b x y)

def CharScale : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ n : ℕ,
    su2WilsonRatio a n * su2Mean b ^ n ≤ su2WilsonRatio b n * su2Mean a ^ n ∧
    0 ≤ su2WilsonRatio b n ∧ su2WilsonRatio b n ≤ su2Mean b ^ n

def tailKernel (N : ℕ) (b : ℝ) (x y : SU2) : ℝ :=
  Sheet.density b x y - ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * su2WilsonRatio b n *
    chebyshevU n (Sheet.dot x y)

def TailOrder : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ (N : ℕ) {n : ℕ} (u : Fin n → SU2) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * (su2Mean a ^ N * tailKernel N b (u i) (u j) -
      su2Mean b ^ N * tailKernel N a (u i) (u j))

end Results.YMSquareBound.Range.Ball
