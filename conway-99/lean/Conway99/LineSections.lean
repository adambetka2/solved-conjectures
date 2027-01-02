module

public import Conway99.BranchSections

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module TriangleForest

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [Fintype α] [DecidableEq α]

def LineSectionBound (L : α → Submodule ℚ W) (Γ : _root_.SimpleGraph α)
    [DecidableRel Γ.Adj] : Prop :=
  ∀ (A : Finset α) (Z : Submodule ℚ W), finrank ℚ Z < finrank ℚ W →
    (∀ a ∈ A, L a ≤ Z) → 2 * A.card ≤ (A.biUnion (fun i => Γ.incidenceFinset i)).card

variable [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {S : Finset V}
  {Q : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ)} {L : α → Submodule ℚ H}
  {Γ : _root_.SimpleGraph α} [DecidableRel Γ.Adj]

local notation "v" => faceColumn H

theorem line_section_bound (h : G.IsSRGWith 99 14 1 2) (m : H = siteModes (eigenspaceF G) S)
    (s : LineSpace v Q) (l : BranchLines v Q L Γ)
    (sp : ∀ a, Submodule.span ℚ {x | ∃ i, v i = x ∧ v i ∈ L a} = L a)
    (cover : ∀ i j, i = j ∨ G.Adj i j → ∃ a, v i ∈ L a ∧ v j ∈ L a) :
    LineSectionBound L Γ := by
  intro A Z dim incl
  have acover : ∀ i, ∃ a, v i ∈ L a := by
    intro i
    obtain ⟨a,u,_⟩ := cover i i (.inl rfl)
    exact ⟨a,u⟩
  have sub : A.biUnion (fun i => Γ.incidenceFinset i) ⊆ Γ.edgeFinset := by
    intro e me
    obtain ⟨i,_,mi⟩ := mem_biUnion.mp me
    exact _root_.SimpleGraph.mem_edgeFinset.mpr (_root_.SimpleGraph.mem_incidenceFinset.mp mi).1
  have k := branchGlue_local l acover sp A _ sub (fun i mi j e =>
    mem_biUnion.mpr ⟨i,mi,_root_.SimpleGraph.mem_incidenceFinset.mpr ((Γ.mem_incidenceSet _ _).mpr e)⟩)
  have z : branchLocal v L A = ⊥ := by
    refine eq_bot_iff.mpr fun f p => line_section_zero s l cover h m p.1 Z dim ?_
    intro c i u fi
    exact incl c (by by_contra no; exact fi (p.2 c no i u))
  rw [z,finrank_bot,zero_add] at k
  exact k

end Conway99.Correspondence
