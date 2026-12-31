module

public import Conway99.DiagonalLiftBinary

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

local notation "F₁" => boundaryTurnExteriorPairs G H
local notation "Z₁" => boundaryTurnExteriorKernel G H

lemma diagonalLift_same (h : G.IsSRGWith 99 14 1 2) (e : W₂' ∈ S)
    (u : DiagonalLiftChoice G d) {z : V × V} (m : z ∈ separated G) :
    W₂' (d (corners G z)).1 (d (corners G z)).2 = W₂' z.1 z.2 := by
  obtain ⟨x,y⟩ := z
  obtain ⟨a,b,q⟩ := corner_circuit h m
  have v : d (corners G (x,y)) ∈ (separated G).filter
      (fun z => corners G z = corners G (x,y)) :=
    mem_filter.mpr (u _ (mem_image_of_mem _ m))
  rw [corner_pairs h q,mem_insert,mem_insert,mem_insert,mem_singleton] at v
  rcases v with v|v|v|v <;> rw [v]
  · exact e.1 y x
  · exact (e.2.2.2 x a y b q).symm
  · exact (e.1 b a).trans (e.2.2.2 x a y b q).symm

def diagonalLiftExtract (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (d : Finset V → V × V) :
    Matrix V V 𝔽 →ₗ[𝔽] (↥(boundaryTurnSquares G H) → 𝔽) where
  toFun X s := X (d s.1).1 (d s.1).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "π₀" => diagonalLiftExtract G H d

lemma diagonalLift_recover (h : G.IsSRGWith 99 14 1 2) (u : DiagonalLiftChoice G d)
    (p : DiagonalLiftSystem G H d L X₂' Y₂') :
    (ι₀) ((π₀) (X₂' + Y₂')) = X₂' + Y₂' := by
  have e := p.binary.1
  ext i j
  by_cases v : (i,j) ∈ separated G
  · rw [boundaryTurn_read_diagonal _ v]
    change (if m : corners G (i,j) ∈ Z₀ then (π₀) (X₂' + Y₂') ⟨_,m⟩ else 0) = _
    split
    · exact diagonalLift_same h e u v
    next n =>
      refine Eq.trans ?_ (diagonalLift_same h e u v)
      exact (p.inactive _ (mem_sdiff.mpr ⟨mem_image_of_mem _ v,n⟩)).symm
  have c : i = j ∨ G.Adj i j := by
    by_contra! r
    exact v (mem_filter.mpr ⟨mem_univ _,Diagonal.mem_across.mpr r⟩)
  have f : (ι₀) ((π₀) (X₂' + Y₂')) i j = 0 := ite_eq_right v
  rw [f]
  rcases c with rfl|a
  · exact (e.2.1 _).symm
  exact (e.2.2.1 _ _ a).symm

theorem diagonalLift_turning (h : G.IsSRGWith 99 14 1 2) (u : DiagonalLiftChoice G d)
    (p : DiagonalLiftSystem G H d (F₀) X₂' Y₂') :
    (π₀) (X₂' + Y₂') ∈ Z₁ := by
  rw [boundaryTurn_exterior_kernel h,diagonalLift_recover h u p,
    boundaryTurn_bracket h p.binary.1,p.binary.2]
  refine ⟨p.signed.binary.1,fun i v => ?_⟩
  rw [← diagonalLift_same h p.signed.binary.1 u (mem_filter.mp v).1]
  exact p.extra _ (mem_image_of_mem _ v)

end Conway99.Correspondence
