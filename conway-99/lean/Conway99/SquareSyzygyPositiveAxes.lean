module

public import Conway99.SquareSyzygyPositiveLast

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}
local notation "𝓓" => squareSyzygyDelete (V:=V)
local notation "𝓑" => squareSyzygyRowRank (V:=V)
local notation "𝓛" => G.neighborFinset
local notation "𝓙" => squareSyzygyActive (V:=V)
variable {P : Finset V} {f : V → ℚ}
local notation "𝓟" => squareSyzygyPositive (V:=V)
local notation "𝓔" => squareSyzygyPositiveSigns G
local notation "Ω" => eigenspaceE G
variable {r : Cells.Root G x false} {a₀ : Fin 7}
local notation "𝓢" => squareSyzygyPositiveShell G

theorem squareSyzygy_positive_axes (r : Cells.Root G x false) (a₀ : Fin 7)
    (J : Finset (Fin 7)) (p : S ≤ (𝓓) (𝓔) x)
    (w : ∀ Z ∈ S, ∀ a, a ≠ a₀ → a ∉ J → ∀ s i, Z (r.pt a s) i = 0) :
    finrank ℚ S ≤ 47 * J.card + 18 + finrank ℚ ((𝓢) x) := by
  induction J using Finset.induction_on generalizing S with
  | empty =>
    simpa using squareSyzygy_positive_last_rank r p a₀ fun Z m a e => w Z m a e (notMem_empty _)
  | @insert a J hJ ih =>
    let y := r.pt a false
    let z := r.pt a true
    let F := (𝓓) S y
    let D := (𝓓) F z
    have r₁ := squareSyzygy_positive_second r.h p (r.touch a false)
    have r₂ : (𝓑) F z ≤ 18 := by
      refine squareSyzygy_positive_third r.h (show F ≤ (𝓓) (𝓔) x from
        le_trans inf_le_left p) (r.touch a true) (r.touch a false) (r.flip a false).symm ?_
      intro Z m i e
      exact squareSyzygy_positive_near r.h
        (show Z ∈ (𝓓) (𝓔) y from ⟨(p m.1).1,m.2⟩) (r.flip a false) e
    have d : D ≤ (𝓓) (𝓔) x := fun _ m => p m.1.1
    have b : ∀ Z ∈ D, ∀ c, c ≠ a₀ → c ∉ J → ∀ s i, Z (r.pt c s) i = 0 := by
      intro Z m c e k s i
      by_cases l : c = a
      · subst c
        cases s
        · exact (squareSyzygy_member_delete.mp m.1).2 _
        exact (squareSyzygy_member_delete.mp m).2 _
      exact w _ m.1.1 _ e (by simp [l,k]) s i
    have t := ih d b
    have f : (𝓑) S y + finrank ℚ F = finrank ℚ S := squareSyzygy_delete_rank S y
    have g : (𝓑) F z + finrank ℚ D = finrank ℚ F := squareSyzygy_delete_rank F z
    change (𝓑) S y ≤ 29 at r₁
    rw [card_insert_of_notMem hJ]
    omega

theorem squareSyzygy_positive_anchor (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (𝓔) ≤ 340 + finrank ℚ ((𝓢) x) := by
  obtain ⟨r⟩ := Cells.any_chart h x
  have t := squareSyzygy_positive_axes r 0 (univ.erase 0) le_rfl (by
    intro Z m a e b
    exact (b (mem_erase.mpr ⟨e,mem_univ _⟩)).elim)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  have s := squareSyzygy_positive_first h (S:=(𝓔)) le_rfl x
  have u := squareSyzygy_delete_rank (𝓔) x
  omega

end Conway99.Correspondence
