module

public import Conway99.DiagonalLiftIntegral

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

def diagonalLiftSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  squareSpace G ⊔ squareDual G

def diagonalLiftPart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (49 : ℚ)⁻¹ • (commutator G).comp (commutator G)

theorem diagonalLift_part (h : G.IsSRGWith 99 14 1 2) (a : X ∈ M) (b : Y ∈ B) :
    diagonalLiftPart G (X + Y) = X := by
  rw [diagonalLiftPart,LinearMap.smul_apply,LinearMap.comp_apply,diagonalLift_twice h a b,
    inv_smul_smul₀ (by norm_num : (49 : ℚ) ≠ 0)]

theorem diagonalLift_space_dim (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (diagonalLiftSpace G) = 2 * m₀ + 67 := by
  have r : M ⊓ B = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro X ⟨p,q⟩
    have e := mixed_double h p.2
    rw [dual_commutes h q,map_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (M) (B)
  rw [r,finrank_bot,dual_square_identity h] at a
  unfold diagonalLiftSpace
  omega

def diagonalLiftFaces (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (separated G).image (corners G)

local notation "F" => diagonalLiftFaces G

lemma diagonalLift_faces_four (h : G.IsSRGWith 99 14 1 2)
    {s : Finset V} (e : s ∈ F) : ((separated G).filter fun z => corners G z = s).card = 4 := by
  obtain ⟨⟨x,y⟩,w,rfl⟩ := mem_image.mp e
  obtain ⟨a,b,r⟩ := corner_circuit h w
  have q : circuit G x a y b := r
  rw [corner_pairs h q]
  simp [q.1,q.2.1,q.2.2.1.ne,q.2.2.2.1.ne.symm,q.2.2.2.2.1.ne,
    q.2.2.2.2.2.ne.symm]

theorem diagonalLift_faces_card (h : G.IsSRGWith 99 14 1 2) : (F).card = 2079 := by
  have e : Set.MapsTo (corners G) (separated G : Set (V × V)) (F : Set (Finset V)) :=
    fun _ m => mem_image_of_mem _ m
  have a := separated_card h
  rw [card_eq_sum_card_fiberwise e,sum_congr rfl fun _ m => diagonalLift_faces_four h m,
    sum_const,smul_eq_mul] at a
  omega

lemma diagonalLift_active_sub (h : G.IsSRGWith 99 14 1 2) : Z₀ ⊆ F := by
  intro s e
  obtain ⟨⟨⟨a,p⟩,q⟩,w,rfl⟩ := mem_image.mp e
  obtain ⟨b,v⟩ := boundaryTurn_fourth h w
  exact mem_image.mpr ⟨(a,q),boundaryTurn_far_pair h v,rfl⟩

lemma diagonalLift_exterior_sub : F₀ ⊆ F := by
  intro s e
  obtain ⟨z,w,rfl⟩ := mem_image.mp e
  exact mem_image_of_mem _ (mem_filter.mp w).1

def diagonalLiftInactive (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) := diagonalLiftFaces G \ boundaryTurnSquares G H

theorem diagonalLift_inactive_card (h : G.IsSRGWith 99 14 1 2) :
    (diagonalLiftInactive G H).card + (Z₀).card = 2079 := by
  rw [diagonalLiftInactive,card_sdiff_add_card_eq_card (diagonalLift_active_sub h),
    diagonalLift_faces_card h]

end Conway99.Correspondence
