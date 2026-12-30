module

public import Conway99.LineStarInverse

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

local notation "E" => periodEdges G

local notation "D" => lineStarTurn G
local notation "Y₀" => lineStarCore G

variable {W : Matrix V V ℚ}

local notation "T" => (Y + W)
local notation "Z" => ((Y + W) * A - (Y + W))

lemma lineStarCore_injective (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ P) (q : Y ∈ P) (e : Y₀ X = Y₀ Y) : X = Y := by
  apply sub_eq_zero.mp
  apply lineStarCore_faithful h ((P).sub_mem p q)
  rw [map_sub,e,sub_self]

theorem LineStarLift.unique (h : G.IsSRGWith 99 14 1 2)
    (p : LineStarLift G Y W) (q : LineStarLift G Y X) : W = X := by
  have a := p.inverse h
  have b := q.inverse h
  have c := lineStarCore_injective h a.1.1 b.1.1 (a.2.1.trans b.2.1.symm)
  exact a.2.2.symm.trans ((congrArg (periodEdges G) c).trans b.2.2)

lemma LineStarLift.difference (h : G.IsSRGWith 99 14 1 2) (p : LineStarLift G Y W)
    (w : circuit G i u j v) :
    commutator G Y i j = (W i u + W i v) - (W j u + W j v) := by
  have e := congrArg (fun M => M i j) p.commute
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.add_apply] at e
  rw [symm_adj p.weight.1,close_common p.weight (fun _ => p.zero j),
    close_common p.weight (fun _ => p.zero i),w.parents h,w.rot.rot.parents h,
    sum_pair w.2.1,sum_pair w.2.1.symm] at e
  rw [commutator_apply,Matrix.sub_apply]
  linarith

theorem LineStarLift.transport (h : G.IsSRGWith 99 14 1 2) (p : LineStarLift G Y W)
    (w : circuit G i u j v) :
    commutator G Y i j + commutator G Y u v = 2 * (W i u - W v j) := by
  rw [p.difference h w,p.difference h w.rot,p.weight.1.apply i u,p.weight.1.apply j u,
    p.weight.1.apply i v,p.weight.1.apply v j]
  ring

theorem lineStarCore_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ((C).map (lineStarCore G)) = finrank ℚ (closedPeriods G) := by
  have a := restrict_rank (closedPeriods G) (lineStarCore G)
  have f : C ⊓ LinearMap.ker (lineStarCore G) = ⊥ := by
    refine eq_bot_iff.mpr fun X p => ?_
    exact lineStarCore_faithful h p.1.1 p.2
  rw [f,finrank_bot,add_zero] at a
  exact a

theorem lineStarCore_interval (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) =
      298 + finrank ℚ ((periodSpace G).map (periodLoads G)) +
        finrank ℚ ((C).map (lineStarCore G)) := by
  rw [lineStarCore_dimension h,surface_square_identity h]

end Conway99.Correspondence
