module

public import Frankl.RelativeAverage
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open IncidenceAlgebra

noncomputable def meetMass (w : F → ℝ) (Y Z : F) : ℝ :=
  ∑ X : F, if (X.1 ∩ Y.1) = Z.1 then w X else 0

noncomputable def meetCost (w : F → ℝ) (Y : F) : ℝ :=
  ∑ Z : F, (mu ℝ Z Y) ^ 2 / meetMass w Y Z

def MeetBound (F : Finset (Finset α)) : Prop :=
  ∀ w : F → ℝ, (∀ X, 0 < w X) → ∏ Y : F, (w Y * meetCost w Y) ≤ 1

def MoebiusGap (F : Finset (Finset α)) : Prop :=
  (∏ Y : F, ((F.card : ℝ) * meetCost (fun _ : F => 1) Y)) <
    ∏ Y : F, ((F.filter (· ⊆ Y.1)).card : ℝ) ^ 2

end Frankl
