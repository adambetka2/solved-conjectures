module

public import Conway99.SquareSyzygyRootSum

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

noncomputable def squareSyzygyCoordinates (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ↥(squareSpace G) →ₗ[ℚ] V × V → ℚ where
  toFun X p := X.val p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def squareSyzygyMetric (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ↥(squareSpace G) →ₗ[ℚ] ↥(squareSpace G) →ₗ[ℚ] ℚ where
  toFun X :=
    { toFun := fun Y => squareSyzygyCoordinates G X ⬝ᵥ squareSyzygyCoordinates G Y
      map_add' := fun Y Z => by rw [map_add,dotProduct_add]
      map_smul' := fun c Y => by rw [map_smul,dotProduct_smul]; rfl }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,map_add,add_dotProduct]
  map_smul' c X := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,map_smul,smul_dotProduct,
      RingHom.id_apply]

omit [DecidableEq V] in
theorem squareSyzygy_metric_zero (X : ↥(squareSpace G)) (d : squareSyzygyMetric G X X = 0) :
    X = 0 := by
  have t : squareSyzygyCoordinates G X = 0 := TriangleForest.eq_zero_of_dotProduct_self_eq_zero d
  apply Subtype.ext
  ext i j
  exact congrFun t (i,j)

noncomputable def squareSyzygyAggregate (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    (↥H → ℚ) →ₗ[ℚ] ↥(LinearMap.ker (squareSyzygyRootSum h H)) →ₗ[ℚ] ↥(squareSpace G) where
  toFun f :=
    { toFun := fun Y => ∑ i, f i • Y.val.val i
      map_add' := fun X Y => by simp [smul_add,sum_add_distrib]
      map_smul' := fun c Y => by
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply,smul_sum]
        exact sum_congr rfl fun _ _ => smul_comm _ _ _ }
  map_add' f g := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,add_smul,
      sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,smul_sum,
      RingHom.id_apply,smul_eq_mul,mul_smul]

theorem squareSyzygy_aggregate_single (i : ↥H) (Y : ↥(LinearMap.ker (squareSyzygyRootSum h H))) :
    squareSyzygyAggregate h H (Pi.single i 1) Y = Y.val.val i := by
  change (∑ j, ((Pi.single i 1 : ↥H → ℚ) j) • Y.val.val j) = _
  simp [Pi.single_apply,ite_smul]

theorem squareSyzygy_aggregate_zero (Y : ↥(LinearMap.ker (squareSyzygyRootSum h H)))
    (d : ∀ f, squareSyzygyAggregate h H f Y = 0) : Y = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact (squareSyzygy_aggregate_single i Y).symm.trans (d _)

end Conway99.Correspondence
