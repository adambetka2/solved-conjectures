module

public import Conway99.DiagonalLiftReading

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

def diagonalLiftPacked (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    (↥(boundaryTurnSquares G H) → 𝔽) →ₗ[𝔽] (V × V → 𝔽) where
  toFun x i := boundaryTurnEmbedding G H x i.1 i.2
  map_add' x y := by funext i; rw [map_add]; rfl
  map_smul' c x := by funext i; rw [map_smul]; rfl

local notation "B₀" => diagonalLiftPacked G H

theorem diagonalLift_comparison (h : G.IsSRGWith 99 14 1 2) (u : DiagonalLiftChoice G d)
    (n : ℕ) :
    diagonalLiftResidues G H d (F₀) n ≤ (Z₁).map (B₀) := by
  intro w z
  obtain ⟨x,y,p,t⟩ := diagonalLift_binary z
  refine ⟨_,diagonalLift_turning h u p,?_⟩
  funext i
  change (ι₀) (diagonalLiftExtract G H d (x + y)) i.1 i.2 = w i
  rw [diagonalLift_recover h u p]
  exact t _ _

theorem diagonalLift_initial (h : G.IsSRGWith 99 14 1 2) (u : DiagonalLiftChoice G d) :
    diagonalLiftResidues G H d (F₀) 1 = (Z₁).map (B₀) := by
  refine le_antisymm (diagonalLift_comparison h u _) ?_
  rintro _ ⟨w,z,rfl⟩
  obtain ⟨l,r⟩ := (boundaryTurn_exterior_kernel h w).mp z
  let W := (ι₀) w
  have b : W ∈ S := boundaryTurn_embedded h (LinearMap.mem_range_self _ _)
  let x := D W
  let y := W + x
  have a : x ∈ S := (boundaryTurn_bracket h b).mp l
  have c : y ∈ S := (S).add_mem b a
  have xx : x + x = 0 := by ext; exact two_same _
  have s : x + y = W := by
    dsimp only [y]
    rw [add_left_comm,xx,add_zero]
  have e : D x = x := bracket_twice h W
  have v : D y = 0 := by
    rw [show y = W + x from rfl,map_add,e]
    exact xx
  have g : DiagonalLiftSystem G H d (F₀) x y := by
    refine ⟨⟨a.1,a.2.1,fun i j => a.2.2.1 i j,fun i k j b t => ?_,fun i j => ?_⟩,
      ⟨c.1,c.2.1,fun i j => c.2.2.1 i j,fun i k j b => c.2.2.2 i k j b,fun i j => ?_⟩,
      fun t m => ?_,fun t m => ?_⟩
    · rw [CharTwo.neg_eq,a.2.2.2 _ _ _ _ t]
    · rw [← bracket_value,e,two_same]
    · rw [← CharTwo.add_eq_zero,← bracket_value,v,Matrix.zero_apply]
    · obtain ⟨k,n⟩ := mem_sdiff.mp m
      obtain ⟨i,f⟩ := u _ k
      rw [← Matrix.add_apply,s,show W = (ι₀) w from rfl,boundaryTurn_read_diagonal _ i,f]
      exact dite_eq_right n
    · obtain ⟨i,k,rfl⟩ := mem_image.mp m
      exact (diagonalLift_same h a u (mem_filter.mp k).1).trans (r _ k)
  refine ⟨x,y,g,fun i j => ?_⟩
  have p (v : 𝔽) : diagonalLiftReduce 1 v = v := by
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective v
    exact map_intCast (diagonalLiftReduce 1) z
  change diagonalLiftReduce 1 (x i j + y i j) = W i j
  rw [p,← Matrix.add_apply,s]

theorem diagonalLift_initial_dimension (h : G.IsSRGWith 99 14 1 2)
    (u : DiagonalLiftChoice G d) :
    (d₁) 1 = finrank 𝔽 (Z₁) := by
  have i : Function.Injective (B₀) := by
    intro w v e
    apply boundaryTurn_embeds h
    ext x y
    exact congrFun e (x,y)
  have f : Function.Injective ((B₀).domRestrict (Z₁)) :=
    fun _ _ e => Subtype.ext (i e)
  dsimp only
  rw [diagonalLift_initial h u,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj f]

end Conway99.Correspondence
