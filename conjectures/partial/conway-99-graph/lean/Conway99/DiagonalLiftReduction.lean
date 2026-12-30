module

public import Conway99.DiagonalLiftChange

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

theorem diagonalLift_integer (h : G.IsSRGWith 99 14 1 2)
    {w : Matrix V V ℤ} (e : diagonalLiftCast w ∈ K) :
    ∃ x y : Matrix V V ℤ, DiagonalLiftSystem G H d L x y ∧ x + y = w := by
  obtain ⟨X,p,Y,q,r,u,v⟩ := (diagonalLift_kernel_iff h).mp e
  have t := diagonalLift_integral h p q ⟨w,r⟩
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := t
  refine ⟨x,y,diagonalLift_descend ⟨diagonalLift_signed_rules p,
      diagonalLift_equal_rules h q,?_,v⟩,?_⟩
  · intro s m
    have z := u s m
    rwa [← r,Matrix.add_apply] at z
  ext i j
  have z := congrFun (congrFun r i) j
  simp only [diagonalLiftCast,Matrix.add_apply,Matrix.of_apply] at z
  rw [Matrix.add_apply]
  exact_mod_cast z

def diagonalLiftReduce (k : ℕ) := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)

def diagonalLiftResidues (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (d : Finset V → V × V) (L : Finset (Finset V)) (k : ℕ) :
    Submodule 𝔽 (V × V → 𝔽) where
  carrier := {w | ∃ x y : Matrix V V (ZMod (2*k)), DiagonalLiftSystem G H d L x y ∧
    ∀ i j, diagonalLiftReduce k (x i j + y i j) = w (i,j)}
  zero_mem' := ⟨0,0,diagonalLift_system_zero G H d L,by simp⟩
  add_mem' := by
    rintro u v ⟨x,y,e,t⟩ ⟨a,b,c,r⟩
    refine ⟨x+a,y+b,e.add c,fun i j => ?_⟩
    rw [Matrix.add_apply,Matrix.add_apply,add_add_add_comm,map_add,t,r,Pi.add_apply]
  smul_mem' := by
    rintro c u ⟨x,y,e,t⟩
    rcases (show ∀ z : 𝔽, z = 0 ∨ z = 1 from by decide) c with rfl|rfl
    · exact ⟨0,0,diagonalLift_system_zero G H d L,by simp⟩
    exact ⟨x,y,e,by rwa [one_smul]⟩

theorem diagonalLift_residue (h : G.IsSRGWith 99 14 1 2) (k : ℕ)
    {w : Matrix V V ℤ} (e : diagonalLiftCast w ∈ K) :
    (fun z : V × V => (w z.1 z.2 : 𝔽)) ∈ diagonalLiftResidues G H d L k := by
  obtain ⟨x,y,p,rfl⟩ := diagonalLift_integer h e
  let f := Int.castRingHom (ZMod (2*k))
  refine ⟨_,_,p.map f,fun i j => ?_⟩
  change diagonalLiftReduce k ((x i j : ZMod (2*k)) + (y i j : ZMod (2*k))) =
    ((x i j + y i j : ℤ) : 𝔽)
  rw [map_add,map_intCast,map_intCast,Int.cast_add]

theorem diagonalLift_reduction (h : G.IsSRGWith 99 14 1 2) (k : ℕ) :
    finrank ℚ (K) ≤ finrank 𝔽 (diagonalLiftResidues G H d L k) := by
  let q : Matrix V V ℚ ≃ₗ[ℚ] (V × V → ℚ) :=
    { toFun := fun X i => X i.1 i.2
      invFun := fun f => Matrix.of fun i j => f (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LinearEquiv.finrank_map_eq q (K)]
  refine reduction_dimension 2 _ _ fun z w => ?_
  obtain ⟨X,e,u⟩ := w
  let y : Matrix V V ℤ := Matrix.of fun i j => z (i,j)
  have f : X = diagonalLiftCast y := by
    ext i j
    exact congrFun u (i,j)
  exact diagonalLift_residue h k (show diagonalLiftCast y ∈ K from f ▸ e)

end Conway99.Correspondence
