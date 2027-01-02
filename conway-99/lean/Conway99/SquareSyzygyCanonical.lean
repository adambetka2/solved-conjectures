module

public import Conway99.SquareSyzygyExchange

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

variable {h : G.IsSRGWith 99 14 1 2}

noncomputable def squareSyzygyCanonical (h : G.IsSRGWith 99 14 1 2)
    (H : Finset V) (i : ↥H) (f : ↥(LinearMap.ker (squareSyzygyBlockTest h H))) : Matrix V V ℚ :=
  Classical.choose (((squareSyzygy_block_unique h H f.val).mp f.property i i.property).exists)

theorem squareSyzygy_canonical (i : ↥H) (f : ↥(LinearMap.ker (squareSyzygyBlockTest h H))) :
    squareSyzygyCanonical h H i f ∈ M ∧
    squareSyzygyBlock G i (squareSyzygyCanonical h H i f) =
      (squareSyzygyFreeBlock h i f.val).val ∧
    ∀ a b, G.Adj i a → G.Adj i b → G.Adj a b →
      (squareSyzygyCanonical h H i f * (A)) a b = 0 :=
  Classical.choose_spec (((squareSyzygy_block_unique h H f.val).mp f.property i i.property).exists)

lemma squareSyzygy_canonical_eq (i : ↥H) (f : ↥(LinearMap.ker (squareSyzygyBlockTest h H))) (p : X ∈ M)
    (q : squareSyzygyBlock G i X = (squareSyzygyFreeBlock h i f.val).val)
    (r : ∀ a b, G.Adj i a → G.Adj i b → G.Adj a b → (X * (A)) a b = 0) :
    squareSyzygyCanonical h H i f = X :=
  ((squareSyzygy_block_unique h H f.val).mp f.property i i.property).unique
    (squareSyzygy_canonical i f) ⟨p,q,r⟩

set_option maxHeartbeats 600000 in
noncomputable def squareSyzygyLift (h : G.IsSRGWith 99 14 1 2) (H : Finset V) (i : ↥H) :
    ↥(LinearMap.ker (squareSyzygyBlockTest h H)) →ₗ[ℚ] ↥(M) where
  toFun f := ⟨squareSyzygyCanonical h H i f,(squareSyzygy_canonical i f).1⟩
  map_add' f g := by
    apply Subtype.ext
    have ⟨p,q,r⟩ := squareSyzygy_canonical i f
    have ⟨l,s,u⟩ := squareSyzygy_canonical i g
    apply squareSyzygy_canonical_eq i (f+g) ((M).add_mem p l)
    · rw [map_add,q,s,Submodule.coe_add,map_add,Submodule.coe_add]
    intro a b x y z
    rw [Matrix.add_mul,Matrix.add_apply,r a b x y z,u a b x y z,add_zero]
  map_smul' c f := by
    apply Subtype.ext
    have ⟨p,q,r⟩ := squareSyzygy_canonical i f
    apply squareSyzygy_canonical_eq i (c • f) ((M).smul_mem c p)
    · rw [map_smul,q,Submodule.coe_smul_of_tower,map_smul,Submodule.coe_smul_of_tower]
    intro a b x y z
    rw [Matrix.smul_mul,Matrix.smul_apply,r a b x y z,smul_zero]

theorem squareSyzygy_lift_zero (i : ↥H) (f : ↥(LinearMap.ker (squareSyzygyBlockTest h H))) :
    squareSyzygyLift h H i f = 0 ↔ squareSyzygyFreeBlock h i f.val = 0 := by
  have ⟨p,q,r⟩ := squareSyzygy_canonical i f
  constructor
  · intro l
    have t : squareSyzygyCanonical h H i f = 0 := congrArg Subtype.val l
    rw [t,map_zero] at q
    exact Subtype.ext q.symm
  intro l
  apply Subtype.ext
  apply squareSyzygy_canonical_eq i f (M).zero_mem
  · rw [map_zero,l]
    rfl
  intro a b _ _ _
  rw [Matrix.zero_mul]
  rfl

end Conway99.Correspondence
