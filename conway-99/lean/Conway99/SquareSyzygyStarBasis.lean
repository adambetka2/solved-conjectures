module

public import Conway99.SquareSyzygyRotationBasis

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

local notation "R" => Cells.Root G x false
variable {W : Matrix V V ℚ}

local notation "K" => squareSyzygyStar G x

theorem squareSyzygy_star_basis (r : R) :
    (K) = Submodule.span ℚ (Set.range (squareSyzygyRotation r)) := by
  refine le_antisymm ?_ (squareSyzygy_rotations_le r)
  intro X p
  have t : squareSyzygySeven r X ∈ (squareSyzygyRotations r).map (squareSyzygySeven r) := by
    rw [squareSyzygy_seven_onto r]
    trivial
  obtain ⟨Y,y,s⟩ := t
  have t : X - Y ∈ (K) ⊓ LinearMap.ker (squareSyzygySeven r) :=
    ⟨Submodule.sub_mem _ p (squareSyzygy_rotations_le r y),
      LinearMap.mem_ker.mpr (by rw [map_sub,s,sub_self])⟩
  rw [squareSyzygy_seven_kernel r,Submodule.mem_bot,sub_eq_zero] at t
  exact t.symm ▸ y

theorem squareSyzygy_star_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (squareSyzygyStar G x) = 7 := by
  obtain ⟨r⟩ := Cells.chart_exists h x (full := false) (by simp)
  have f := restrict_rank (squareSyzygyStar G x) (squareSyzygySeven r)
  have p : squareSyzygyStar G x = squareSyzygyRotations r := squareSyzygy_star_basis r
  rw [squareSyzygy_seven_kernel r,finrank_bot,add_zero] at f
  rw [← f,p,squareSyzygy_seven_onto,finrank_top,finrank_pi,Fintype.card_fin]

theorem squareSyzygy_block_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ ((M).map (squareSyzygyBlock G x)) + 7 = finrank ℚ (M) := by
  rw [← squareSyzygy_star_rank h x]
  exact restrict_rank _ _

theorem squareSyzygy_star_extension (h : G.IsSRGWith 99 14 1 2) (x : V) (p : X ∈ M) :
    ∃! Y : Matrix V V ℚ, Y ∈ M ∧ squareSyzygyBlock G x Y = squareSyzygyBlock G x X ∧
      ∀ a b, G.Adj x a → G.Adj x b → G.Adj a b → (Y * (A)) a b = 0 := by
  obtain ⟨r⟩ := Cells.chart_exists h x (full := false) (by simp)
  have t : squareSyzygySeven r X ∈ (squareSyzygyRotations r).map (squareSyzygySeven r) := by
    rw [squareSyzygy_seven_onto r]
    trivial
  obtain ⟨Z,z,eq⟩ := t
  have u := squareSyzygy_rotations_le r z
  have d : X - Z ∈ M := Submodule.sub_mem _ p u.1
  have l : squareSyzygyBlock G x (X-Z) = squareSyzygyBlock G x X := by
    rw [map_sub,LinearMap.mem_ker.mp u.2,sub_zero]
  have k : squareSyzygySeven r (X-Z) = 0 := by rw [map_sub,eq,sub_self]
  refine ⟨X-Z,⟨d,l,?_⟩,?_⟩
  · intro a b e f n
    obtain ⟨i,t,rfl⟩ := r.onto _ e
    have v : ((X-Z) * (A)) (r.pt i false) (r.pt i true) = 0 := congrFun k i
    rw [unique h e f n (r.touch i (!t)) (r.flip i t)]
    cases t
    · exact v
    rw [squareSyzygy_side_skew h d.1 (r.flip i true)]
    change -(((X-Z) * (A)) (r.pt i false) (r.pt i true)) = 0
    rw [v,neg_zero]
  rintro Y ⟨y,f,o⟩
  have q : squareSyzygySeven r Y = 0 := by
    funext i
    exact o _ _ (r.touch i false) (r.touch i true) (r.flip i false)
  have w : Y-(X-Z) ∈ squareSyzygyStar G x ⊓ LinearMap.ker (squareSyzygySeven r) :=
    ⟨⟨Submodule.sub_mem _ y d,LinearMap.mem_ker.mpr (by rw [map_sub,l,f,sub_self])⟩,
      LinearMap.mem_ker.mpr (by rw [map_sub,q,k,sub_self])⟩
  rwa [squareSyzygy_seven_kernel r,Submodule.mem_bot,sub_eq_zero] at w

end Conway99.Correspondence
