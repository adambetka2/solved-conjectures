module

public import SquareGap.Range.LinkContraction
public import MassGap.Opposite.Sphere
public import MassGap.ScaleAnomaly.RoughClusters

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

open Gromov.Quantum.ThermalScale YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
def MixedBound : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ [NeZero (2*K)] {b : ℝ}, 0 ≤ b →
    ∀ (A : Finset (ScaleAnomaly.Plaq4 (2*K) (2*K)))
      (r : ScaleAnomaly.Plaq4 (2*K) (2*K) → ℝ), (∀ a ∈ A, r a ∈ Set.Icc 0 b) →
      wilsonExpect4 (2*K) (2*K) b (fun U =>
        ∏ a ∈ A, (Sheet.single b / Sheet.single (r a) *
          Real.exp ((r a - b) * plaqTrace a U))) ≤ 1

def PlaquetteBound : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ [NeZero (2*K)] {b : ℝ}, 0 ≤ b →
    ∀ a : ScaleAnomaly.Plaq4 (2*K) (2*K),
    su2Mean b ≤ wilsonExpect4 (2*K) (2*K) b (plaqTrace a)

def MultiplierBound : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
    ∀ {n : ℕ} (u : Fin n → SU2) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * (Sheet.density b (u i) (u j) - Sheet.density a (u i) (u j))

end Results.YMSquareBound.Range.Ball
