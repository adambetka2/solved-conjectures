module

public import Frankl.Fibres
public import Mathlib.Combinatorics.SetFamily.HarrisKleitman
public import Mathlib.Data.Finset.Sups
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def hull (F : Finset (Finset α)) := F.biUnion powerset

@[simp] theorem mem_hull : A ∈ hull F ↔ ∃ B ∈ F, A ⊆ B := by
  simp [hull]

theorem hull_lower (F : Finset (Finset α)) : IsLowerSet (↑(hull F) : Set (Finset α)) := by
  intro A B hba ha
  obtain ⟨C, hc, hac⟩ := mem_hull.mp ha
  exact mem_hull.mpr ⟨C, hc, Subset.trans hba hac⟩

theorem hull_closure (F : Finset (Finset α)) :
    (↑(hull F) : Set (Finset α)) = lowerClosure (↑F : Set (Finset α)) := by
  ext A
  exact mem_hull.trans mem_lowerClosure.symm

noncomputable def traceEntropy (G : Finset (Finset α)) (W : Finset α) : ℝ :=
  (∑ R ∈ G, (Real.log G.card - Real.log (lifts G W (R ∩ W)).card)) / G.card

noncomputable def meanSize (F : Finset (Finset α)) (W : Finset α) : ℝ :=
  (∑ A ∈ F, ((A ∩ W).card : ℝ)) / F.card

def ProjectionBound (F G : Finset (Finset α)) (W : Finset α) : Prop :=
  Real.log (F ⊼ G).card ≥ Real.log F.card / 2 + meanSize F W * Real.log 2 +
    traceEntropy G W - (W.card : ℝ) * Real.log 2

end Frankl
