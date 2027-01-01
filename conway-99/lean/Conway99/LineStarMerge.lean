module

public import Conway99.LineStarSystem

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

local notation "W" => edgeHalf G

local notation "L" => lineStarResponse G
local notation "σ" => exchangeDiagonals G

local notation "α" => lineStarAngle

local notation "E" => periodEdges G
local notation "Y₀" => lineStarCore G

local notation "D" => lineStarCompanion G
local notation "U" => L 3 (D X)
local notation "V₋" => L (-4) (F X)

variable {Q N K : Matrix V V ℚ}

lemma LineStarPair.merge_fixed (p : LineStarPair G Q N K) :
    σ ((Q + N) * A - (Q + N)) = (Q + N) * A - (Q + N) := by
  have z : (Q + N) * A - (Q + N) = (2 : ℚ) • Q - (5 : ℚ) • N := by
    rw [p.merge]
    module
  rw [z,p.fixed]

lemma LineStarPair.merge_residual (p : LineStarPair G Q N K) :
    lineStarResidual G (Q + N) = ((Q + N) * A - (Q + N)) + ((Q + N) * A - (Q + N))ᵀ := by
  unfold lineStarResidual
  rw [transpose_sub,transpose_mul,adjMatrix_transpose,p.symm.eq]
  module

lemma LineStarPair.merge_square (p : LineStarPair G Q N K) (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G i u j v) :
    lineStarResidual G (Q + N) i j = lineStarResidual G (Q + N) u v := by
  let Z := (Q + N) * A - (Q + N)
  have e : (Z - (2 : ℚ) • signProjection G Z) i j = Z i j :=
    congrArg (fun M => M i j) p.merge_fixed
  rw [Matrix.sub_apply,Matrix.smul_apply,sign_circuit h _ w,smul_eq_mul] at e
  rw [p.merge_residual]
  change (Z + Zᵀ) i j = (Z + Zᵀ) u v
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.transpose_apply]
  linarith

theorem LineStarPair.lift (p : LineStarPair G Q N K) (h : G.IsSRGWith 99 14 1 2) :
    LineStarLift G (Q + N) ((7 : ℚ) • K) := by
  refine ⟨p.symm,fun i => ?_,fun i j a => ?_,fun i j a => ?_,
    (closeSpace G).smul_mem _ p.weight,fun i => ?_,fun i j k a b c => ?_,?_,?_,
    fun i u j v => p.merge_square h⟩
  · rw [Matrix.add_apply,(p.diag i).1,(p.diag i).2,add_zero]
  · rw [Matrix.add_apply,(p.edge a).1,(p.edge a).2,add_zero]
  · rw [p.merge,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,(p.edge a).1,
      (p.edge a).2,smul_zero,smul_zero,sub_zero]
  · rw [Matrix.smul_apply,p.zero,smul_zero]
  · rw [Matrix.smul_apply,Matrix.smul_apply,p.tips h a b c]
  · rw [Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,eigen_center h p.positive (by norm_num),
      eigen_center h p.negative (by norm_num),p.center,smul_zero,add_zero,add_zero]
  · have H := p.merge_skew
    rw [p.skew,smul_sub] at H
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [add_comm (A * _)]
    exact (sub_eq_sub_iff_add_eq_add.mp H).symm

end Conway99.Correspondence
