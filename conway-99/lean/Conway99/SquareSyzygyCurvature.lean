module

public import Conway99.SquareSyzygyAggregate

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

noncomputable local instance squareSyzygyLoadGroup (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    AddCommGroup ↥(LinearMap.ker (squareSyzygyRootSum h H)) :=
  Module.addCommMonoidToAddCommGroup ℚ

noncomputable def squareSyzygyCurvature (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  squareSyzygyExchange (W:=↥(squareSpace G)) (P:=↥(LinearMap.ker (squareSyzygyRootSum h H))) (S:=↥H → ℚ)
    (squareSyzygyAggregate h H) (squareSyzygyMetric G)

noncomputable def squareSyzygyCurvatureRank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  finrank ℚ (LinearMap.range (squareSyzygyCurvature h H))

theorem squareSyzygy_curvature_rank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (LinearMap.ker (squareSyzygyRootSum h H)) ≤
      finrank ℚ (M) + squareSyzygyCurvatureRank h H :=
  squareSyzygy_exchange_rank (W:=↥(squareSpace G)) (P:=↥(LinearMap.ker (squareSyzygyRootSum h H)))
    (S:=↥H → ℚ) (B:=squareSyzygyAggregate h H) (b:=squareSyzygyMetric G)
    (squareSyzygy_metric_zero (G:=G)) (squareSyzygy_aggregate_zero (h:=h) (H:=H))

lemma squareSyzygy_aggregate_product (X Y : ↥(LinearMap.ker (squareSyzygyRootSum h H)))
    (u v : ↥H → ℚ) :
    squareSyzygyMetric G (squareSyzygyAggregate h H v X) (squareSyzygyAggregate h H u Y) =
      ∑ i, ∑ j, v i * (u j * squareSyzygyMetric G (X.val.val i) (Y.val.val j)) := by
  change squareSyzygyMetric G (∑ i, v i • X.val.val i) (∑ j, u j • Y.val.val j) = _
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem squareSyzygy_curvature_zero (X : ↥(LinearMap.ker (squareSyzygyRootSum h H))) :
    X ∈ LinearMap.ker (squareSyzygyCurvature h H) ↔
      ∀ i j (Y : ↥(LinearMap.ker (squareSyzygyRootSum h H))),
        squareSyzygyMetric G (X.val.val i) (Y.val.val j) =
          squareSyzygyMetric G (X.val.val j) (Y.val.val i) := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro l i j Y
    have d := congrFun (congrFun (l (Pi.single j 1)) (Pi.single i 1)) Y
    change squareSyzygyMetric G (squareSyzygyAggregate h H (Pi.single i 1) X)
      (squareSyzygyAggregate h H (Pi.single j 1) Y) -
      squareSyzygyMetric G (squareSyzygyAggregate h H (Pi.single j 1) X)
        (squareSyzygyAggregate h H (Pi.single i 1) Y) = 0 at d
    simp only [squareSyzygy_aggregate_single] at d
    exact sub_eq_zero.mp d
  intro l u
  funext v Y
  change squareSyzygyMetric G (squareSyzygyAggregate h H v X) (squareSyzygyAggregate h H u Y) -
    squareSyzygyMetric G (squareSyzygyAggregate h H u X) (squareSyzygyAggregate h H v Y) = 0
  rw [sub_eq_zero,squareSyzygy_aggregate_product,squareSyzygy_aggregate_product,sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [l i j Y,mul_left_comm]

end Conway99.Correspondence
