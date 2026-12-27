module

public import SquareGap.Range.CharacterKernel
public import SquareGap.Range.LinkBounds
public import SquareGap.Range.Statement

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

namespace Results.YMSquareBound.Range

namespace Direction

def Source : Prop :=
  ∀ (V : Fin 4 → ℝ) (w : SU2), √(qnormSq V) ≤ 73 / 20 →
    su2Expect V (fun u => chebyshevU 4 (qdot u.1 w.1)) ≤ 5 / 24

def PairError : Prop :=
  ∀ {b : ℝ} {h : Fin 4 → Fin 4 → ℝ} (k : Fin 4) (ι : Fin 2 ↪ Fin 4)
    (V : Fin 4 → SU2), 0 ≤ b → b ≤ 13/20 → (∀ i, size h i ≤ 13/4) →
    (∀ i, ι i ≠ k) →
    ∀ (s : Fin 2 → ℝ), (∀ i, 0 ≤ s i) →
    (∀ i, s i = 0 ∨ s i + drop b (size h k) ≤ size h (ι i)) →
    Linked (fibre (marg (squareAction b h) k) ι V)
      (reach (drop b (size h k)) s +
        3/4 * (averageCurve (size h k ^ 2 + b ^ 2) ((size h k - b)^2) * (b * size h k)^2))

def RangeTarget : Prop := WilsonRange (631 / 1000)

end Direction

end Results.YMSquareBound.Range
