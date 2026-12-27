module

public import SurfaceGap
public import SquareGap.LinkIntegral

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

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet

variable {L T : ℕ} [NeZero L] [NeZero T]

def Single (A : Finset (Plaq L T)) (e : Link4 L T) : Prop :=
  ∃ p ∈ A, e ∈ edges p ∧ ∀ q ∈ A, e ∈ edges q → q = p

def Connected (X : Finset (Plaq L T)) : Prop :=
  ∀ A ⊆ X, A.Nonempty → A ≠ X → ∃ e, Single A e ∧ Single (X \ A) e

def weight (b : ℝ) (X : Finset (Plaq L T)) : ℝ :=
  haar (∏ p ∈ X, excess b p)

def power (b : ℝ) (n : ℕ) : ℝ :=
  (Results.YMSurfaceGap.scale (2 * b) / Results.YMSurfaceGap.scale b ^ 2 - 1) * su2Mean b ^ (n - 2)

def SurfaceEstimate : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ {b : ℝ}, 0 ≤ b → ∀ {X : Finset (Plaq L T)}, X ⊆ plaqs L T → 2 ≤ X.card →
      Connected X → |weight b X| ≤ power b X.card

def BoundaryZero : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ {b : ℝ} {X : Finset (Plaq L T)}, X ⊆ plaqs L T → (∃ e, Single X e) → weight b X = 0

end Results.YMSquareBound.Range.Sheet
