module

public import SquareGap.Range.ForestCancellation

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

namespace Results.YMSquareBound.Range.Count
abbrev Port := Fin 4 × Bool
abbrev Pair := Port × Port

def pairs : Finset Pair := univ.filter fun e => e.1.1 < e.2.1

def ports (e : Pair) : Finset Port := {e.1, e.2}

def oddAt {I J : Type*} [DecidableEq J] (f : I → Finset J)
    (X : Finset I) (j : J) : Prop := Odd (X.filter fun i => j ∈ f i).card

def parity {I J : Type*} [Fintype J] [DecidableEq J] (f : I → Finset J)
    (X : Finset I) : Finset J :=
  open Classical in univ.filter (oddAt f X)

def EvenFaces {L T : ℕ} [NeZero L] [NeZero T] (X : Finset (Plaq L T)) : Prop :=
  parity edges X = ∅

def Minimal {L T : ℕ} [NeZero L] [NeZero T] (X : Finset (Plaq L T)) : Prop :=
  EvenFaces X ∧ ∀ A ⊆ X, A.Nonempty → A ≠ X → ¬ EvenFaces A

def rate : ℝ := 23 / 100

def completions (F : Finset Pair) : Finset (Finset Pair) :=
  (pairs \ F).powerset.filter fun Y => parity ports Y = parity ports F

def LocalCount : Prop :=
  ∀ F ⊆ pairs, (parity ports F).Nonempty → (∑ Y ∈ completions F, rate ^ Y.card) ≤ 1

open Classical in
def cycles {L T : ℕ} [NeZero L] [NeZero T] (p : Plaq L T) : Finset (Finset (Plaq L T)) :=
  (plaqs L T).powerset.filter fun X => p ∈ X ∧ Minimal X

def CycleCount : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T → ∀ p ∈ plaqs L T,
    (∑ X ∈ cycles p, rate ^ (X.card - 1)) ≤ 1

open Classical in
def supportedSheets {L T : ℕ} [NeZero L] [NeZero T] (p : Plaq L T) : Finset (Finset (Plaq L T)) :=
  (plaqs L T).powerset.filter fun X => p ∈ X ∧ Sheet.Connected X ∧ ∀ e, ¬ Sheet.Single X e

def SupportedCount : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T → ∀ p ∈ plaqs L T,
    (∑ X ∈ supportedSheets p, ((1 : ℝ) / 5) ^ (X.card - 1)) ≤ 1

end Results.YMSquareBound.Range.Count
