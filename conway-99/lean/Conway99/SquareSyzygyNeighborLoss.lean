module

public import Conway99.SquareSyzygyRowWeights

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

noncomputable def squareSyzygyCornerRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Submodule ℚ (Matrix V V ℚ)) (x j : V) :=
  finrank ℚ ((S.map (squareSyzygyFormRow j)).map (atNeighbors G x))

local notation "𝓒" => squareSyzygyCornerRank G

theorem SquareSyzygyCopy.corner_rank (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (x : V) :
    2 * squareSyzygyRowRank S x ≤ ∑ j ∈ G.neighborFinset x, (𝓒) S x j := by
  let f := ((𝓡) x).comp S.subtype
  let g := fun j : ↥((𝓛) x) => (atNeighbors G x).comp (((𝓡) j.val).comp S.subtype)
  let r := squareSyzygyVertexWeight (V:=V)
  have a : ∀ X Y : ↥S, (∀ j, g j (X + r j.val • Y) = 0) →
      f X = 0 ∧ f Y = 0 := by
    intro X Y b
    have d : ∀ i j, G.Adj x i → G.Adj x j → (X.val + r i • Y.val) i j = 0 := by
      intro i j e l
      exact congrFun (b ⟨i,(G.mem_neighborFinset _ _).mpr e⟩) ⟨j,(G.mem_neighborFinset _ _).mpr l⟩
    obtain ⟨m,n⟩ := p.two_rows h X.property Y.property squareSyzygy_vertex_injective d
    exact ⟨funext m,funext n⟩
  have t := squareSyzygy_double_rank f g (fun j => r j.val) a
  rw [← sum_coe_sort ((𝓛) x) ((𝓒) S x)]
  have u : LinearMap.range f = S.map ((𝓡) x) := by
    ext z
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨X.val,X.property,rfl⟩
    rintro ⟨X,b,rfl⟩
    exact ⟨⟨X,b⟩,rfl⟩
  have v (j : ↥((𝓛) x)) : LinearMap.range (g j) =
      (S.map ((𝓡) j.val)).map (atNeighbors G x) := by
    ext z
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨_,⟨X.val,X.property,rfl⟩,rfl⟩
    rintro ⟨_,⟨X,b,rfl⟩,rfl⟩
    exact ⟨⟨X,b⟩,rfl⟩
  rw [u] at t
  refine t.trans (sum_le_sum fun j _ => ?_)
  rw [v j]
  exact le_rfl

theorem SquareSyzygyCopy.corner_drop (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x j) :
    (𝓒) S x j + (𝓑) ((𝓓) S x) j ≤ (𝓑) S j := by
  have a : ((𝓓) S x).map ((𝓡) j) ≤ (S.map ((𝓡) j)) ⊓ LinearMap.ker (atNeighbors G x) := by
    rintro _ ⟨Z,b,rfl⟩
    refine ⟨⟨Z,b.1,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact p.corner h b e ((G.mem_neighborFinset _ _).mp i.property)
  unfold squareSyzygyCornerRank squareSyzygyRowRank
  exact (Nat.add_le_add_left (Submodule.finrank_mono a) _).trans_eq
    (restrict_rank (S.map ((𝓡) j)) (atNeighbors G x))

theorem SquareSyzygyCopy.neighbor_loss (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (x : V) :
    2 * (𝓑) S x + ∑ j ∈ G.neighborFinset x, (𝓑) ((𝓓) S x) j ≤
      ∑ j ∈ G.neighborFinset x, (𝓑) S j := by
  refine (Nat.add_le_add_right (p.corner_rank h x) _).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun j b => p.corner_drop h ((G.mem_neighborFinset _ _).mp b)

end Conway99.Correspondence
