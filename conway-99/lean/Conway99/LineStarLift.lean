module

public import Conway99.LineStarPairs
public import Conway99.ChannelSpace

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

def lineStarResidual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (Y : Matrix V V ℚ) :=
  G.adjMatrix ℚ * Y + Y * G.adjMatrix ℚ - (2 : ℚ) • Y

structure LineStarLift (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Y W : Matrix V V ℚ) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0
  next : ∀ ⦃i j⦄, G.Adj i j → (Y * G.adjMatrix ℚ) i j = 0
  weight : W ∈ closeSpace G
  zero : ∀ i, W i i = 0
  tips : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → W j k = W i k
  centered : (Y + W) * TriangleForest.onesMatrix V = 0
  commute : G.adjMatrix ℚ * (Y + W) = (Y + W) * G.adjMatrix ℚ
  same : ∀ ⦃i u j v⦄, circuit G i u j v →
    lineStarResidual G Y i j = lineStarResidual G Y u v

omit [DecidableEq V] in
lemma lineStarResidual_sum (Y W : Matrix V V ℚ) :
    lineStarResidual G (Y + W) = lineStarResidual G Y + lineStarResidual G W := by
  simp only [lineStarResidual,Matrix.mul_add,Matrix.add_mul,smul_add]
  abel

omit [DecidableEq V] in
lemma lineStarResidual_commute (c : A * Y = Y * A) :
    lineStarResidual G Y = (2 : ℚ) • (Y * A - Y) := by
  rw [lineStarResidual,c]
  module

lemma lineStarResidual_weight (h : G.IsSRGWith 99 14 1 2)
    (p : W ∈ closeSpace G) (q : circuit G i u j v) :
    lineStarResidual G W i j = lineStarResidual G W u v := by
  have EE : lineStarResidual G W = shift G W - (3 : ℚ) • W := by
    rw [lineStarResidual,shift_apply]
    module
  rw [EE,Matrix.sub_apply,Matrix.sub_apply,shift_square h p q,shift_square h p q.rot,
    Matrix.smul_apply,Matrix.smul_apply,p.2 q.1 (q.missing h),p.2 q.rot.1 (q.rot.missing h)]
  ring

lemma lineStarTurn_centered (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    D X * J = 0 := by
  rw [lineStarTurn_apply,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,adjMatrix_mul_ones h,
    Matrix.mul_smul,centered_rows h p.1,smul_zero,smul_zero,add_zero]

theorem lineStar_lift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ C) :
    LineStarLift G (Y₀ X) (E X) := by
  have q : X ∈ P := p.1
  have f : Y₀ X + E X = D X := sub_add_cancel _ _
  refine ⟨lineStarCore_symm h q,lineStarCore_diag h q,fun _ _ => lineStarCore_edge h q,
    (lineStarCore_closed h q).mp p,periodEdges_close _,fun _ => half_off _ (by simp),?_,?_,?_,?_⟩
  · intro i j k a b c
    rw [period_edges_edge h q.1.1 b,period_edges_edge h q.1.1 c,((closed_period_iff h).mp p).2 a b c]
  · rw [f,lineStarTurn_centered h q]
  · rw [f,lineStarTurn_commute h q]
  · intro i u j v w
    have e := lineStarResidual_sum (G := G) (Y₀ X) (E X)
    rw [f,lineStarResidual_commute (lineStarTurn_commute h q),lineStarTurn_inverse h q] at e
    have g := lineStarResidual_weight h (periodEdges_close X) w
    have t := congrArg (fun M => M i j) e
    have z := congrArg (fun M => M u v) e
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at t z
    have a := ((dual_iff h).mp q.1.1).2.2.2.1 w
    linarith

end Conway99.Correspondence
