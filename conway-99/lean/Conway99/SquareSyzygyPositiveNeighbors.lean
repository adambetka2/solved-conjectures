module

public import Conway99.BoundaryTurnIncidences
public import Conway99.SquareSyzygyRowBound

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

lemma squareSyzygy_neighbor_links (h : G.IsSRGWith 99 14 1 2)
    (a : H ⊆ G.neighborFinset x) (t : x ≠ z) :
    (H ∩ G.neighborFinset z).card + (if G.Adj x z then 1 else 0) ≤ 2 := by
  have w : H ∩ G.neighborFinset z ⊆ common G x z := inter_subset_inter_right a
  have s := card_le_card w
  split_ifs with e
  · obtain ⟨y,b,c⟩ := Diagonal.triangle h e
    rw [triangle_common h e b c,card_singleton] at s
    omega
  rw [two h (mem_across.mpr ⟨t,e⟩)] at s
  omega

theorem squareSyzygy_neighbor_total (h : G.IsSRGWith 99 14 1 2) (m : x ∈ P) :
    ∑ y ∈ P ∩ G.neighborFinset x, (P ∩ G.neighborFinset y).card ≤ 2 * (P.card - 1) := by
  let H := P ∩ G.neighborFinset x
  have a : H ⊆ G.neighborFinset x := inter_subset_right
  have u := sum_le_sum (s:=P.erase x) (fun z b =>
    squareSyzygy_neighbor_links h a (ne_of_mem_erase b).symm)
  rw [sum_add_distrib,← sum_filter] at u
  have w : (P.erase x).filter (fun z => G.Adj x z) = H := by
    ext z
    simp only [mem_filter,mem_erase,H,mem_inter,_root_.SimpleGraph.mem_neighborFinset]
    exact ⟨fun b => ⟨b.1.2,b.2⟩,fun b => ⟨⟨b.2.ne.symm,b.1⟩,b.2⟩⟩
  simp only [w,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem m,Nat.cast_id] at u
  rw [mul_comm _ 2] at u
  rw [boundaryTurn_incident_count,← sum_erase_add _ _ m,inter_eq_left.mpr a]
  exact u

end Conway99.Correspondence
