module

public import Conway99.LineStarModes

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

def lineStarResponse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :
    Module.End ℚ (Matrix V V ℚ) where
  toFun Y := (t + 2) • Y - (t + 1) • edgeHalf G Y - edgeHalf G Y * G.adjMatrix ℚ
  map_add' X Y := by rw [map_add,Matrix.add_mul,smul_add,smul_add]; abel
  map_smul' c X := by
    simp only [map_smul,Matrix.smul_mul,RingHom.id_apply]
    module

omit [DecidableEq V] in
lemma lineStarResponse_apply (Y : Matrix V V ℚ) (t : ℚ) :
    lineStarResponse G t Y = (t + 2) • Y - (t + 1) • W Y - W Y * A := rfl

omit [DecidableEq V] in
lemma LineStarMode.response_diag (p : LineStarMode G t Y) (i : V) :
    lineStarResponse G t Y i i = 0 := by
  rw [lineStarResponse_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,p.diag,p.diag_mul,half_off _ (by simp)]
  simp

lemma LineStarMode.response_edge (p : LineStarMode G t Y)
    (h : G.IsSRGWith 99 14 1 2) (q : lineStarLevel G Y) (e : G.Adj i j) :
    lineStarResponse G t Y i j = 0 := by
  rw [lineStarResponse_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,p.weight_edge h q e,p.edge e]
  simp only [smul_eq_mul]
  ring

lemma LineStarMode.response_pair (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G i u j v) :
    lineStarResponse G t Y i j = (t + 2) * Y i j - (Y i u + Y i v) := by
  rw [lineStarResponse_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,half_off _ (w.missing h),smul_zero,sub_zero,
    close_common (lineStar_weight_close Y) (fun z => (w.missing h z).elim),
    w.parents h,sum_pair w.2.1,p.edge w.2.2.1,p.edge w.2.2.2.2.2.symm]
  rfl

theorem LineStarMode.response_eigen (p : LineStarMode G t Y)
    (h : G.IsSRGWith 99 14 1 2) (e : t = 3 ∨ t = -4) :
    lineStarResponse G t Y * A = t • lineStarResponse G t Y := by
  rw [lineStarResponse_apply,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc,p.eigen,adjMatrix_sq_rat h]
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    p.weight_center,smul_zero]
  rcases e with rfl | rfl <;> module

end Conway99.Correspondence
