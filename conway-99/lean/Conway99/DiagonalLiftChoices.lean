module

public import Conway99.DiagonalLiftSpace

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

def DiagonalLiftChoice (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (d : Finset V → V × V) :
    Prop :=
  ∀ s ∈ diagonalLiftFaces G, d s ∈ separated G ∧ corners G (d s) = s

theorem diagonalLift_choice_exists (h : G.IsSRGWith 99 14 1 2) :
    ∃ d, DiagonalLiftChoice G d := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; decide)
  have f : ∀ s ∈ F, ∃ p ∈ separated G, corners G p = s := fun _ e => mem_image.mp e
  choose! d e u using f
  exact ⟨d,fun s m => ⟨e s m,u s m⟩⟩

def diagonalLiftReading (d : Finset V → V × V) (L : Finset (Finset V)) :
    Matrix V V ℚ →ₗ[ℚ] (↥L → ℚ) where
  toFun X s := X (d s.val).1 (d s.val).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonalLiftTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (d : Finset V → V × V) (L : Finset (Finset V)) :=
  (diagonalLiftReading d (diagonalLiftInactive G H)).prod
    ((diagonalLiftReading d L).comp (diagonalLiftPart G))

def diagonalLiftKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (d : Finset V → V × V) (L : Finset (Finset V)) :=
  diagonalLiftSpace G ⊓ LinearMap.ker (diagonalLiftTest G H d L)

local notation "K" => diagonalLiftKernel G H d L

theorem diagonalLift_kernel_iff (h : G.IsSRGWith 99 14 1 2) :
    W ∈ K ↔ ∃ X ∈ M, ∃ Y ∈ B, X + Y = W ∧
      (∀ s ∈ I₀, W (d s).1 (d s).2 = 0) ∧ (∀ s ∈ L, X (d s).1 (d s).2 = 0) := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨X,p,Y,q,r⟩ := Submodule.mem_sup.mp u
    have e : (diagonalLiftReading d (I₀) W,diagonalLiftReading d L (P W)) = (0,0) :=
      LinearMap.mem_ker.mp v
    have f := Prod.mk.inj e
    have z := f.2
    rw [← r,diagonalLift_part h p q] at z
    exact ⟨X,p,Y,q,r,fun s m => congrFun f.1 ⟨s,m⟩,fun s m => congrFun z ⟨s,m⟩⟩
  rintro ⟨X,p,Y,q,rfl,a,b⟩
  refine ⟨Submodule.mem_sup.mpr ⟨X,p,Y,q,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  change (diagonalLiftReading d (I₀) (X + Y),diagonalLiftReading d L (P (X + Y))) = (0,0)
  rw [diagonalLift_part h p q]
  exact Prod.ext (funext fun s => a _ s.property) (funext fun s => b _ s.property)

theorem diagonalLift_cost (h : G.IsSRGWith 99 14 1 2) (d : Finset V → V × V)
    (L : Finset (Finset V)) :
    2 * m₀ + (Z₀).card ≤ 2012 + L.card + finrank ℚ (diagonalLiftKernel G H d L) := by
  let f := diagonalLiftTest G H d L
  have a := image_dimension (U) f
  have b := Submodule.finrank_le ((U).map f)
  rw [Module.finrank_prod,finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,
    Fintype.card_coe,Fintype.card_coe] at b
  rw [diagonalLift_space_dim h] at a
  have y := diagonalLift_inactive_card (H := H) h
  change _ ≤ _ + finrank ℚ ↥(U ⊓ LinearMap.ker f)
  omega

end Conway99.Correspondence
