module

public import Conway99.DiagonalLiftLaws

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

local notation "F" => diagonalLiftFaces G
local notation "I₀" => diagonalLiftInactive G H
local notation "U" => diagonalLiftSpace G
local notation "P" => diagonalLiftPart G

variable {L : Finset (Finset V)} {d : Finset V → V × V}

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {X₁ X₂ Y₁ Y₂ : Matrix V V R}

local notation "K" => diagonalLiftKernel G H d L

omit [DecidableEq V] in
lemma DiagonalLiftSigned.map (f : R →+* R') (e : DiagonalLiftSigned G X₁) :
    DiagonalLiftSigned G (X₁.map f) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i j a => ?_,fun i u j v a => ?_,fun i j => ?_⟩
  · exact congrArg f (e.symm i j)
  · simp [e.diag]
  · simp [e.edge a]
  · simp only [Matrix.map_apply,e.square a,map_neg]
  simpa only [map_add,map_sum,map_zero,Matrix.map_apply] using congrArg f (e.shift i j)

omit [DecidableEq V] in
lemma DiagonalLiftEqual.map (f : R →+* R') (e : DiagonalLiftEqual G Y₁) :
    DiagonalLiftEqual G (Y₁.map f) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i j a => ?_,fun i u j v a => ?_,fun i j => ?_⟩
  · exact congrArg f (e.symm i j)
  · simp [e.diag]
  · simp [e.edge a]
  · exact congrArg f (e.square a)
  simpa only [map_sum,Matrix.map_apply] using congrArg f (e.commutes i j)

lemma DiagonalLiftSystem.map (f : R →+* R') (e : DiagonalLiftSystem G H d L X₁ Y₁) :
    DiagonalLiftSystem G H d L (X₁.map f) (Y₁.map f) := by
  refine ⟨e.signed.map f,e.other.map f,fun s m => ?_,fun s m => ?_⟩
  · simpa only [map_add,map_zero,Matrix.map_apply] using congrArg f (e.inactive s m)
  simp [e.extra s m]

omit [DecidableEq V] in
lemma diagonalLift_signed_rules (e : X ∈ M) : DiagonalLiftSigned G X := by
  refine ⟨fun i j => e.1.symm.apply j i,e.1.diag,e.1.edge,e.1.square,fun i j => ?_⟩
  have a : shift G X = 0 := LinearMap.mem_ker.mp e.2.2
  have b := congrFun (congrFun a i) j
  rwa [shift_apply,Matrix.add_apply,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at b

lemma diagonalLift_equal_rules (h : G.IsSRGWith 99 14 1 2) (e : Y ∈ B) :
    DiagonalLiftEqual G Y := by
  obtain ⟨u,v,w,q,y⟩ := (dual_iff h).mp e
  refine ⟨fun i j => u.apply j i,v,w,q,fun i j => ?_⟩
  have t := congrFun (congrFun y i) j
  rwa [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply] at t

theorem diagonalLift_descend {X Y : Matrix V V ℤ}
    (b : DiagonalLiftSystem G H d L (diagonalLiftCast X) (diagonalLiftCast Y)) :
    DiagonalLiftSystem G H d L X Y := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j
    exact Int.cast_injective (α := ℚ) (b.signed.symm i j)
  · intro i
    simpa [diagonalLiftCast] using b.signed.diag i
  · intro i j e
    simpa [diagonalLiftCast] using b.signed.edge e
  · intro i a j t e
    have z := b.signed.square e
    simp only [diagonalLiftCast,Matrix.of_apply] at z
    exact_mod_cast z
  · intro i j
    have z := b.signed.shift i j
    simp only [diagonalLiftCast,Matrix.of_apply] at z
    exact_mod_cast z
  · intro i j
    exact Int.cast_injective (α := ℚ) (b.other.symm i j)
  · intro i
    simpa [diagonalLiftCast] using b.other.diag i
  · intro i j e
    simpa [diagonalLiftCast] using b.other.edge e
  · intro i a j t e
    exact Int.cast_injective (α := ℚ) (b.other.square e)
  · intro i j
    have z := b.other.commutes i j
    simp only [diagonalLiftCast,Matrix.of_apply] at z
    exact_mod_cast z
  · intro s m
    have z := b.inactive s m
    simp only [diagonalLiftCast,Matrix.of_apply] at z
    exact_mod_cast z
  intro s m
  simpa [diagonalLiftCast] using b.extra s m

end Conway99.Correspondence
