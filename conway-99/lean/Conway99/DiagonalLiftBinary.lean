module

public import Conway99.DiagonalLiftTargets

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

local notation "d₀" => fun (n : ℕ) => finrank 𝔽 (diagonalLiftResidues G H d L n)
local notation "d₁" => fun (n : ℕ) => finrank 𝔽 (diagonalLiftResidues G H d (F₀) n)

variable {X₂' Y₂' W₂' : Matrix V V 𝔽} {w : V × V → 𝔽}

local notation "ι₀" => boundaryTurnEmbedding G H

lemma diagonalLift_reduce_comp {a b : ℕ} (e : a ∣ b) (x : ZMod (2*b)) :
    diagonalLiftReduce a (ZMod.castHom (Nat.mul_dvd_mul_left 2 e) (ZMod (2*a)) x) =
      diagonalLiftReduce b x := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,map_intCast,map_intCast]

theorem diagonalLift_decreasing {a b : ℕ} (e : a ∣ b) :
    diagonalLiftResidues G H d L b ≤ diagonalLiftResidues G H d L a := by
  rintro w ⟨x,y,p,t⟩
  let f := ZMod.castHom (Nat.mul_dvd_mul_left 2 e) (ZMod (2*a))
  refine ⟨_,_,p.map f,fun i j => ?_⟩
  simp only [Matrix.map_apply,← map_add]
  exact (diagonalLift_reduce_comp e _).trans (t i j)

theorem diagonalLift_binary {n : ℕ} (e : w ∈ diagonalLiftResidues G H d L n) :
    ∃ x y : Matrix V V 𝔽, DiagonalLiftSystem G H d L x y ∧
      ∀ i j, x i j + y i j = w (i,j) := by
  obtain ⟨x,y,t,p⟩ := e
  refine ⟨_,_,t.map (diagonalLiftReduce n),fun i j => ?_⟩
  simp only [Matrix.map_apply,← map_add,p]

omit [DecidableEq V] in
lemma DiagonalLiftSigned.binary (e : DiagonalLiftSigned G X₂') :
    X₂' ∈ S ∧ D X₂' = X₂' := by
  refine ⟨⟨e.symm,e.diag,fun _ _ h => e.edge h,fun i a j b t => ?_⟩,?_⟩
  · rw [e.square t]
    exact neg_eq_of_add_eq_zero_right (two_same _)
  ext i j
  rw [bracket_value]
  exact (eq_neg_of_add_eq_zero_left (e.shift i j)).trans
    (neg_eq_of_add_eq_zero_right (two_same _))

omit [DecidableEq V] in
lemma DiagonalLiftEqual.binary (e : DiagonalLiftEqual G Y₂') :
    Y₂' ∈ S ∧ D Y₂' = 0 := by
  refine ⟨⟨e.symm,e.diag,fun _ _ h => e.edge h,fun _ _ _ _ h => e.square h⟩,?_⟩
  ext i j
  rw [bracket_value,e.commutes]
  exact two_same _

lemma DiagonalLiftSystem.binary (p : DiagonalLiftSystem G H d L X₂' Y₂') :
    X₂' + Y₂' ∈ S ∧ D (X₂' + Y₂') = X₂' := by
  have a := p.signed.binary
  have b := p.other.binary
  exact ⟨(S).add_mem a.1 b.1,by rw [map_add,a.2,b.2,add_zero]⟩

end Conway99.Correspondence
