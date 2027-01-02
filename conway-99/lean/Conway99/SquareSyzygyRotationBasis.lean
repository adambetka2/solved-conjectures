module

public import Conway99.SquareSyzygyLocalTurns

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

def squareSyzygyRotation (r : R) (i : Fin 7) :=
  boundary G (triangleTurn x (r.pt i false) (r.pt i true))

def squareSyzygyRotations (r : R) :=
  Submodule.span ℚ (Set.range (squareSyzygyRotation r))

lemma squareSyzygy_turn_off (r : R) (i : Fin 7)
    (j : V) (m : j ∈ across G x) (k : V) :
    triangleTurn x (r.pt i false) (r.pt i true) j k = 0 := by
  have t (b : Bool) : r.pt i b ≠ j := by
    intro e
    exact (mem_across.mp m).2 (e ▸ r.touch i b)
  simp [triangleTurn,directedTriple,(mem_across.mp m).1,t]

lemma squareSyzygy_turn_kronecker (r : R) (i j : Fin 7) :
    triangleTurn x (r.pt i false) (r.pt i true) (r.pt j false) (r.pt j true) =
      if i = j then 1 else 0 := by
  have n : r.pt i true ≠ r.pt j false := fun t => Bool.noConfusion (r.inj t).2
  have k : r.pt i false ≠ r.pt j true := fun t => Bool.noConfusion (r.inj t).2
  have u (b : Bool) : r.pt i b = r.pt j b ↔ i = j :=
    ⟨fun t => (r.inj t).1,fun t => t ▸ rfl⟩
  simp [triangleTurn,directedTriple,Matrix.single_apply,(r.touch j true).ne,
    (r.touch j false).ne,n,k,u]

lemma squareSyzygy_rotation_read (r : R) (i j : Fin 7) :
    squareSyzygySeven r (squareSyzygyRotation r i) j =
      if i = j then -12 else 0 := by
  have p := triangle_turn r.h (r.touch i false) (r.touch i true) (r.flip i false)
  change (boundary G (triangleTurn x (r.pt i false) (r.pt i true)) * (A))
    (r.pt j false) (r.pt j true) = _
  rw [squareSyzygy_turn_value r.h p (squareSyzygy_turn_off r i) (r.touch j false)
    (r.touch j true) (r.flip j false),squareSyzygy_turn_kronecker]
  split <;> norm_num

lemma squareSyzygy_rotations_le (r : R) : squareSyzygyRotations r ≤ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact squareSyzygy_turn_local r.h
    (triangle_turn r.h (r.touch i false) (r.touch i true) (r.flip i false))
    (squareSyzygy_turn_off r i)

theorem squareSyzygy_seven_onto (r : R) :
    (squareSyzygyRotations r).map (squareSyzygySeven r) = ⊤ := by
  apply top_unique
  intro f _
  refine ⟨∑ i, (-(f i)/12) • squareSyzygyRotation r i,?_,?_⟩
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,squareSyzygy_rotation_read]
  rw [sum_eq_single j]
  · rw [ite_eq_left rfl]
    ring
  · intro i _ ne
    rw [ite_eq_right ne,mul_zero]
  · simp

end Conway99.Correspondence
