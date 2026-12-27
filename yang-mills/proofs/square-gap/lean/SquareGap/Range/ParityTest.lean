module

public import SquareGap.Range.CycleCount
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
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet

variable {L T : ℕ} [NeZero L] [NeZero T]

def sym (b : ℝ) (p : Plaq L T) : Fun (Link4 L T) :=
  ((1 : ℝ) / 2) • (excess b p + excess (-b) p)

def alt (b : ℝ) (p : Plaq L T) : Fun (Link4 L T) :=
  ((1 : ℝ) / 2) • (excess b p - excess (-b) p)

def symVar (b : ℝ) : ℝ :=
  (single (2 * b) + 1) / (2 * single b ^ 2) - 1

def EvenReduction : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ {X : Finset (Plaq L T)}, X ⊆ plaqs L T →
      (∀ A ⊆ X, A.Nonempty → ¬ Count.EvenFaces A) → ∀ b : ℝ,
      weight b X = haar (∏ p ∈ X, sym b p)

def OddBound : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ {X : Finset (Plaq L T)}, X ⊆ plaqs L T → 2 ≤ X.card → Connected X →
      ¬ Count.EvenFaces X → ∀ b : ℝ, (weight b X) ^ 2 ≤ symVar b ^ X.card

def response (p : Plaq L T) (b : ℝ) (X : Finset (Plaq L T)) : ℝ :=
  |Activity.connected (plaquettes L T b) p (X.erase p)| *
    (101 / 100) ^ X.card * (X.card - 1 : ℕ)

def ResponseTail : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T → ∀ p ∈ plaqs L T,
    ∀ {b : ℝ}, 0 ≤ b → b ≤ 9 / 10 →
      (∑ X ∈ Count.supportedSheets p with 256 ≤ X.card, response p b X) ≤ 1 / 100

end Results.YMSquareBound.Range.Sheet
