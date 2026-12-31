module

public import Conway99.LineStarTransport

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

def lineStarTurn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (5 : ℚ) • LinearMap.id - lineStarForm G

def lineStarCore (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := lineStarTurn G - periodEdges G

omit [DecidableEq V] in
lemma lineStarTurn_apply (X : Matrix V V ℚ) :
    lineStarTurn G X = X * A + (2 : ℚ) • X := by
  change (5 : ℚ) • X - ((3 : ℚ) • X - X * A) = X * A + (2 : ℚ) • X
  module

lemma lineStarCore_apply (X : Matrix V V ℚ) :
    lineStarCore G X = lineStarTurn G X - E X := rfl

lemma lineStarTurn_commute (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    A * lineStarTurn G X = lineStarTurn G X * A := by
  obtain ⟨_,_,_,_,c⟩ := (dual_iff h).mp p.1.1
  rw [lineStarTurn_apply,Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_smul,c,
    Matrix.add_mul,Matrix.smul_mul]

lemma lineStarTurn_inverse (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    lineStarTurn G X * A - lineStarTurn G X = (10 : ℚ) • X := by
  rw [lineStarTurn_apply,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,adjMatrix_sq_rat h]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    centered_rows h p.1,smul_zero]
  module

lemma lineStar_edges_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P)
    (c : A * E X = E X * A) : E X = 0 := by
  have d (i : V) : E X i i = 0 := half_off _ (by simp)
  have f := periodEdges_close (G := G) X
  ext i j
  rw [Matrix.zero_apply]
  by_cases a : G.Adj i j
  · have g := period_edges_load h p.1.1 i
    rw [centered_rows h p.1,Matrix.zero_apply,← sum_subset
      (subset_univ (G.neighborFinset i)) (fun k _ e =>
        show E X i k = 0 from half_off _ fun b => e ((G.mem_neighborFinset _ _).mpr b))] at g
    have q (k : V) (w : k ∈ G.neighborFinset i) : E X i k = E X i j :=
      lineStar_transport h f d c ((G.mem_neighborFinset _ _).mp w) a
    rw [sum_congr rfl q,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
      h.regular i,nsmul_eq_mul] at g
    norm_num at g
    exact g
  · exact half_off _ a

theorem lineStarCore_faithful (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P)
    (z : lineStarCore G X = 0) : X = 0 := by
  have w := sub_eq_zero.mp (show lineStarTurn G X - E X = 0 from z)
  have c := lineStarTurn_commute h p
  rw [w] at c
  have e := lineStarTurn_inverse h p
  rw [w,lineStar_edges_zero h p c,Matrix.zero_mul,sub_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (by norm_num)

end Conway99.Correspondence
