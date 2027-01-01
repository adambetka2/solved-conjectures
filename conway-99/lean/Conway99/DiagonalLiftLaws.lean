module

public import Conway99.DiagonalLiftChoices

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

structure DiagonalLiftSigned (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (X : Matrix V V R) : Prop where
  symm : ∀ i j, X i j = X j i
  diag : ∀ i, X i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → X i j = 0
  square : ∀ ⦃i a j b⦄, circuit G i a j b → X i j = -X a b
  shift : ∀ i j, (∑ k ∈ G.neighborFinset i, X k j) +
    (∑ k ∈ G.neighborFinset j, X i k) + X i j = 0

structure DiagonalLiftEqual (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix V V R) : Prop where
  symm : ∀ i j, Y i j = Y j i
  diag : ∀ i, Y i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0
  square : ∀ ⦃i a j b⦄, circuit G i a j b → Y i j = Y a b
  commutes : ∀ i j, (∑ k ∈ G.neighborFinset i, Y k j) =
    (∑ k ∈ G.neighborFinset j, Y i k)

structure DiagonalLiftSystem (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (d : Finset V → V × V) (L : Finset (Finset V)) (X Y : Matrix V V R) : Prop where
  signed : DiagonalLiftSigned G X
  other : DiagonalLiftEqual G Y
  inactive : ∀ s ∈ diagonalLiftInactive G H, X (d s).1 (d s).2 + Y (d s).1 (d s).2 = 0
  extra : ∀ s ∈ L, X (d s).1 (d s).2 = 0

omit [DecidableEq V] in
lemma DiagonalLiftSigned.add (p : DiagonalLiftSigned G X₁) (q : DiagonalLiftSigned G X₂) :
    DiagonalLiftSigned G (X₁ + X₂) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i j e => ?_,fun i a j b e => ?_,fun i j => ?_⟩
  · rw [Matrix.add_apply,Matrix.add_apply,p.symm i j,q.symm i j]
  · rw [Matrix.add_apply,p.diag,q.diag,add_zero]
  · rw [Matrix.add_apply,p.edge e,q.edge e,add_zero]
  · rw [Matrix.add_apply,Matrix.add_apply,p.square e,q.square e,neg_add]
  simp only [Matrix.add_apply,sum_add_distrib]
  linear_combination p.shift i j + q.shift i j

omit [DecidableEq V] in
lemma DiagonalLiftEqual.add (p : DiagonalLiftEqual G Y₁) (q : DiagonalLiftEqual G Y₂) :
    DiagonalLiftEqual G (Y₁ + Y₂) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i j e => ?_,fun i a j b e => ?_,fun i j => ?_⟩
  · rw [Matrix.add_apply,Matrix.add_apply,p.symm i j,q.symm i j]
  · rw [Matrix.add_apply,p.diag,q.diag,add_zero]
  · rw [Matrix.add_apply,p.edge e,q.edge e,add_zero]
  · rw [Matrix.add_apply,Matrix.add_apply,p.square e,q.square e]
  simp only [Matrix.add_apply,sum_add_distrib,p.commutes,q.commutes]

lemma DiagonalLiftSystem.add (p : DiagonalLiftSystem G H d L X₁ Y₁)
    (q : DiagonalLiftSystem G H d L X₂ Y₂) :
    DiagonalLiftSystem G H d L (X₁ + X₂) (Y₁ + Y₂) := by
  refine ⟨p.signed.add q.signed,p.other.add q.other,fun s m => ?_,fun s m => ?_⟩
  · rw [Matrix.add_apply,Matrix.add_apply,add_add_add_comm,p.inactive s m,q.inactive s m,add_zero]
  rw [Matrix.add_apply,p.extra s m,q.extra s m,add_zero]

lemma diagonalLift_system_zero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (d : Finset V → V × V) (L : Finset (Finset V)) :
    DiagonalLiftSystem G H d L (0 : Matrix V V R) 0 := by
  constructor
  · constructor <;> simp
  · constructor <;> simp
  · simp
  simp

end Conway99.Correspondence
