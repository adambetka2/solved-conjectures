module

public import Conway99.SquareSyzygyPositiveDistance
public import Conway99.OuterModes
public import Conway99.LineStarForms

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

theorem squareSyzygy_positive_first (h : G.IsSRGWith 99 14 1 2)
    (p : S ≤ (𝓔)) (i : V) : (𝓑) S i ≤ 40 := by
  have t : S.map ((𝓡) i) ≤ (Ω) ⊓ LinearMap.ker (atNeighbors G i) := by
    rintro _ ⟨Y,b,rfl⟩
    refine ⟨squareSyzygy_positive_row (p b) _,LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact (squareSyzygy_positive_iff.mp (p b)).1.edge ((G.mem_neighborFinset _ _).mp j.property)
  exact (Submodule.finrank_mono t).trans_eq (local_dimensions h i).1

lemma squareSyzygy_positive_near (h : G.IsSRGWith 99 14 1 2)
    (p : Z ∈ (𝓓) (𝓔) x) (e : G.Adj x y) (f : G.Adj x i) :
    Z y i = 0 :=
  (squareSyzygy_copy_signs (show (𝓔) ≤ signs G from inf_le_left)).corner h p e f

theorem squareSyzygy_positive_second (h : G.IsSRGWith 99 14 1 2)
    (p : S ≤ (𝓓) (𝓔) x) (e : G.Adj x y) : (𝓑) S y ≤ 29 := by
  have t : S.map ((𝓡) y) ≤ (Ω) ⊓ LinearMap.ker (pairCutPointEval (neighborModeSites G x y)) := by
    rintro _ ⟨Y,b,rfl⟩
    refine ⟨squareSyzygy_positive_row (p b).1 _,LinearMap.mem_ker.mpr ?_⟩
    funext i
    rcases (neighborMode_mem_sites.mp i.property).1 with l|l
    · exact squareSyzygy_positive_near h (p b) e l
    exact (squareSyzygy_positive_iff.mp (p b).1).1.edge l
  exact (Submodule.finrank_mono t).trans_eq (neighborMode_site_kernel h e).1

theorem squareSyzygy_positive_third (h : G.IsSRGWith 99 14 1 2)
    (p : S ≤ (𝓓) (𝓔) x) (e : G.Adj x y) (f : G.Adj x z) (u : G.Adj y z)
    (w : ∀ Z ∈ S, ∀ i, G.Adj z i → Z y i = 0) : (𝓑) S y ≤ 18 := by
  have t : S.map ((𝓡) y) ≤ siteModes (Ω) (outerPoints G {x,y,z}) := by
    rintro _ ⟨Y,b,rfl⟩
    refine ⟨squareSyzygy_positive_row (p b).1 _,?_⟩
    intro i a
    have d := (squareSyzygy_positive_iff.mp (p b).1).1
    change Y y i = 0
    by_contra v
    apply a
    rw [outer_mem]
    constructor
    · simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun l => v (l.symm ▸ d.edge e.symm),fun l => v (by rw [l,d.diag]),
        fun l => v (l.symm ▸ d.edge u)⟩
    intro j l r
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl
    · exact v (squareSyzygy_positive_near h (p b) e r.symm)
    · exact v (d.edge r.symm)
    exact v (w Y b i r.symm)
  have a : G.IsNClique 3 {x,y,z} := _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,u⟩
  exact (Submodule.finrank_mono t).trans_eq (outer_mode_ranks h _ a).2.1

end Conway99.Correspondence
