module

public import Conway99.LineStarLift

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

lemma LineStarLift.weight_edge (p : LineStarLift G Y W)
    (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) : (W * A) i j = W i j := by
  obtain ⟨k,b,c⟩ := Diagonal.triangle h e
  rw [close_common p.weight (fun _ => p.zero i),triangle_common h e b c,sum_singleton,
    p.weight.1.apply k i,p.weight.1.apply j i,p.tips c.symm b.symm e.symm]

lemma LineStarLift.far (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j) :
    Z i j = 0 := by
  rw [Matrix.sub_apply,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,
    p.next e,p.weight_edge h e,p.edge e,sub_self]

lemma LineStarLift.diagonal (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2)
    (i : V) : Z i i = 0 := by
  have y : (Y * A) i i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun j a => p.edge ((G.mem_neighborFinset _ _).mp a)
  have w : (W * A) i i = 0 := by
    have e : (Y * A * A) i i = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun j a => p.next ((G.mem_neighborFinset _ _).mp a)
    rw [Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.smul_apply,p.diag,y] at e
    have c := congrArg (fun M => M i i) p.centered
    simp only [Matrix.add_mul,Matrix.add_apply,Matrix.zero_apply,close_row p.weight,p.zero] at c
    norm_num at e
    linarith
  rw [Matrix.sub_apply,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,y,w,p.diag,p.zero]
  ring

lemma LineStarLift.eq_pair (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G i u j v) : Z i j = Z u v := by
  have f := lineStarResidual_sum (G := G) Y W
  rw [lineStarResidual_commute p.commute] at f
  have d := congrArg (fun M => M i j) f
  have b := congrArg (fun M => M u v) f
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at d b
  rw [p.same w,lineStarResidual_weight h p.weight w] at d
  linarith

lemma LineStarLift.times (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) :
    Z * A + (2 : ℚ) • Z = (10 : ℚ) • T := by
  rw [Matrix.sub_mul,Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,p.centered]
  module

omit [DecidableEq V] in
lemma LineStarLift.center (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) :
    Z * J = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,p.centered,
    smul_zero,sub_zero]

end Conway99.Correspondence
