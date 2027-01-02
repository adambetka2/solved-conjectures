module

public import Conway99.SquareSyzygyRowSupport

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

omit [DecidableEq V] in
lemma squareSyzygy_row_zero : (𝓑) S x = 0 ↔ ∀ Z ∈ S, ∀ j, Z x j = 0 := by
  rw [squareSyzygyRowRank,Submodule.finrank_eq_zero]
  constructor
  · intro a Z e j
    have d : ((𝓡) x) Z ∈ S.map ((𝓡) x) := ⟨Z,e,rfl⟩
    rw [a,Submodule.mem_bot] at d
    exact congrFun d j
  intro b
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨Z,d,rfl⟩
  rw [Submodule.mem_bot]
  exact funext (b Z d)

omit [DecidableEq V] in
lemma squareSyzygy_deleted_zero (S : Submodule ℚ (Matrix V V ℚ)) (x : V) :
    (𝓑) ((𝓓) S x) x = 0 :=
  squareSyzygy_row_zero.mpr fun _ d => (squareSyzygy_member_delete.mp d).2

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma SquareSyzygyCopy.active_edge (p : SquareSyzygyCopy G S) (m : j ∈ (𝓙) S x) :
    x ≠ j ∧ ¬G.Adj x j := by
  obtain ⟨Z,b,d⟩ := squareSyzygy_active.mp m
  exact ⟨fun a => d (a ▸ p.diag Z b x),fun e => d (p.edge Z b e)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem SquareSyzygyCopy.active_drop (p : SquareSyzygyCopy G S) (m : j ∈ (𝓙) S x) :
    (𝓑) ((𝓓) S x) j < (𝓑) S j := by
  obtain ⟨Z,b,d⟩ := squareSyzygy_active.mp m
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.map_mono inf_le_left) ?_
  intro w
  have t : ((𝓡) j) Z ∈ S.map ((𝓡) j) := ⟨Z,b,rfl⟩
  obtain ⟨Y,y,e⟩ := w t
  apply d
  rw [← (p.symm _ b).apply x j]
  have s : Y j x = Z j x := congrFun e x
  rw [← s,(p.symm _ y.1).apply x j]
  exact (squareSyzygy_member_delete.mp y).2 j

omit [DecidableEq V] in
theorem squareSyzygy_smallest_row (p : 0 < finrank ℚ S) :
    ∃ x, 0 < (𝓑) S x ∧ ∀ j, 0 < (𝓑) S j → (𝓑) S x ≤ (𝓑) S j := by
  have t : (univ.filter fun i => 0 < (𝓑) S i).Nonempty := by
    obtain ⟨Z,a,b⟩ := (Submodule.ne_bot_iff S).mp
      (fun e => p.ne' (Submodule.finrank_eq_zero.mpr e))
    by_contra v
    apply b
    ext i j
    have u : (𝓑) S i = 0 := by
      by_contra k
      exact v ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero k⟩⟩
    exact squareSyzygy_row_zero.mp u _ a j
  obtain ⟨x,a,b⟩ := exists_min_image _ ((𝓑) S) t
  exact ⟨x,(mem_filter.mp a).2,fun j e => b j (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

end Conway99.Correspondence
