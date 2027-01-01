module

public import Conway99.BoundaryTurnExterior

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "B" => squareDual G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "D" => bracket G
local notation "C" => commutator G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "F₀" => boundaryTurnExterior G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "r₀" => boundaryTurnOrdered G H

variable {X Y W : Matrix V V ℚ}

def diagonalLiftCast (W : Matrix V V ℤ) : Matrix V V ℚ :=
  Matrix.of fun i j => (W i j : ℚ)

def DiagonalLiftIntegral (X : Matrix V V ℚ) : Prop :=
  ∃ W : Matrix V V ℤ, X = diagonalLiftCast W

omit [Fintype V] [DecidableEq V] in
lemma diagonalLift_integral_iff :
    DiagonalLiftIntegral X ↔ ∀ i j, ∃ d : ℤ, X i j = d := by
  constructor
  · rintro ⟨W,rfl⟩ i j
    exact ⟨W i j,rfl⟩
  intro t
  choose z e using t
  exact ⟨Matrix.of z,by ext i j; exact e i j⟩

omit [DecidableEq V] in
lemma diagonalLift_commutator (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (e : DiagonalLiftIntegral X) : DiagonalLiftIntegral (commutator G X) := by
  obtain ⟨W,rfl⟩ := e
  rw [diagonalLift_integral_iff]
  intro i j
  refine ⟨(∑ k ∈ G.neighborFinset i, W k j) - ∑ k ∈ G.neighborFinset j, W i k,?_⟩
  rw [commutator_apply,Matrix.sub_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply]
  simp [diagonalLiftCast]

theorem diagonalLift_twice (h : G.IsSRGWith 99 14 1 2)
    (a : X ∈ M) (b : Y ∈ B) :
    C (C (X + Y)) = (49 : ℚ) • X := by
  have v : C Y = 0 := dual_commutes h b
  rw [map_add,v,add_zero,mixed_double h a.2]

theorem diagonalLift_difference (h : G.IsSRGWith 99 14 1 2)
    (a : X ∈ M) (b : Y ∈ B) (e : circuit G i u j v) :
    (X + Y) i j - (X + Y) u v = 2 * X i j := by
  have r := (dual_iff h).mp b
  rw [Matrix.add_apply,Matrix.add_apply,a.1.square e,r.2.2.2.1 e]
  ring

lemma diagonalLift_two_integral (h : G.IsSRGWith 99 14 1 2)
    (a : X ∈ M) (b : Y ∈ B) (w : DiagonalLiftIntegral (X + Y)) :
    DiagonalLiftIntegral ((2 : ℚ) • X) := by
  rw [diagonalLift_integral_iff]
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases q : i = j
  · exact ⟨0,by rw [q,a.1.diag,mul_zero,Int.cast_zero]⟩
  by_cases e : G.Adj i j
  · exact ⟨0,by rw [a.1.edge e,mul_zero,Int.cast_zero]⟩
  obtain ⟨u,v,k⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨q,e⟩)
  obtain ⟨r,y⟩ := diagonalLift_integral_iff.mp w i j
  obtain ⟨s,z⟩ := diagonalLift_integral_iff.mp w u v
  exact ⟨r-s,by rw [← diagonalLift_difference h a b k,y,z,Int.cast_sub]⟩

theorem diagonalLift_integral (h : G.IsSRGWith 99 14 1 2)
    (a : X ∈ M) (b : Y ∈ B) (w : DiagonalLiftIntegral (X + Y)) :
    DiagonalLiftIntegral X ∧ DiagonalLiftIntegral Y := by
  have l := diagonalLift_commutator G (diagonalLift_commutator G w)
  rw [diagonalLift_twice h a b] at l
  have f := diagonalLift_two_integral h a b w
  have x : DiagonalLiftIntegral X := by
    refine diagonalLift_integral_iff.mpr fun i j => ?_
    obtain ⟨r,y⟩ := diagonalLift_integral_iff.mp l i j
    obtain ⟨s,z⟩ := diagonalLift_integral_iff.mp f i j
    rw [Matrix.smul_apply,smul_eq_mul] at y z
    refine ⟨r-24*s,?_⟩
    push_cast
    rw [← y,← z]
    ring
  refine ⟨x,diagonalLift_integral_iff.mpr fun i j => ?_⟩
  obtain ⟨r,y⟩ := diagonalLift_integral_iff.mp w i j
  obtain ⟨s,z⟩ := diagonalLift_integral_iff.mp x i j
  refine ⟨r-s,?_⟩
  rw [Int.cast_sub,← y,← z,Matrix.add_apply]
  abel

end Conway99.Correspondence
