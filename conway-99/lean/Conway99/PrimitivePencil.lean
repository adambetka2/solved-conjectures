module

public import Conway99.EdgeGap
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

variable {ι κ : Type}

noncomputable def primitiveBlock (f : Module.Basis ι ℚ (eigenspaceF G))
    (e : Module.Basis κ ℚ (eigenspaceE G)) :
    Matrix V V ℚ →ₗ[ℚ] Matrix ι κ ℚ where
  toFun X := Matrix.of fun i j => (f i).val ⬝ᵥ X *ᵥ (e j).val
  map_add' X Y := by ext; simp only [of_apply,add_mulVec,dotProduct_add,Matrix.add_apply]
  map_smul' t X := by
    ext
    simp only [of_apply,smul_mulVec,dotProduct_smul,Matrix.smul_apply,RingHom.id_apply]

noncomputable def primitivePencil (c : Corners G) (f : Module.Basis ι ℚ (eigenspaceF G))
    (e : Module.Basis κ ℚ (eigenspaceE G)) : Submodule ℂ (Matrix ι κ ℂ) :=
  Submodule.span ℂ ((fun X : Matrix ι κ ℚ => X.map (algebraMap ℚ ℂ)) ''
    ((primitive c).map (primitiveBlock f e) : Set (Matrix ι κ ℚ)))

def PrimitiveExclusion : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ (c : Corners G)
      (f : Module.Basis (Fin 44) ℚ (eigenspaceF G))
      (e : Module.Basis (Fin 54) ℚ (eigenspaceE G))
      (X : Matrix (Fin 44) (Fin 54) ℂ), X ∈ primitivePencil c f e → X ≠ 0 → 42 ≤ X.rank

end Conway99.Correspondence
