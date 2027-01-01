module

public import Conway99.LineStarCore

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

lemma lineStarCore_symm (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    (Y₀ X).IsSymm := by
  rw [lineStarCore_apply,lineStarTurn_apply]
  exact ((dual_product_symm h p.1.1).add (((dual_iff h).mp p.1.1).1.smul _)).sub
    (periodEdges_close _).1

lemma lineStarCore_diag (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) (i : V) :
    Y₀ X i i = 0 := by
  rw [lineStarCore_apply,lineStarTurn_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    dual_product_diag h p.1.1,((dual_iff h).mp p.1.1).2.1,period_edges_apply,
    half_off _ (by simp : ¬ G.Adj i i)]
  simp

lemma lineStarTurn_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) (a : G.Adj i j) :
    D X i j = (X * A) i j := by
  rw [lineStarTurn_apply,Matrix.add_apply,Matrix.smul_apply,((dual_iff h).mp p.1.1).2.2.1 a]
  simp

lemma lineStarCore_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) (a : G.Adj i j) :
    Y₀ X i j = 0 := by
  rw [lineStarCore_apply,Matrix.sub_apply,lineStarTurn_edge h p a,period_edges_edge h p.1.1 a,
    sub_self]

lemma lineStarCore_far (X : Matrix V V ℚ) (a : ¬ G.Adj i j) :
    Y₀ X i j = (X * A) i j + 2 * X i j := by
  rw [lineStarCore_apply,lineStarTurn_apply,Matrix.sub_apply,Matrix.add_apply,period_edges_apply,
    half_off _ a,sub_zero]
  rfl

lemma lineStarCore_next (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P)
    (a : G.Adj i j) (b : G.Adj i k) (c : G.Adj j k) :
    (Y₀ X * A) i j = (X * A) i j - (X * A) i k := by
  have v := sub_eq_iff_eq_add.mp (lineStarTurn_inverse h p)
  rw [lineStarCore_apply,Matrix.sub_mul,v,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    ((dual_iff h).mp p.1.1).2.2.1 a,smul_zero,zero_add,lineStarTurn_edge h p a,
    close_common (periodEdges_close X) (fun _ => half_off _ (by simp)),
    triangle_common h a b c,sum_singleton,period_edges_edge h p.1.1 b]

theorem lineStarCore_closed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    X ∈ C ↔ ∀ ⦃i j⦄, G.Adj i j → (Y₀ X * A) i j = 0 := by
  have v := dual_product_symm h p.1.1
  constructor
  · intro q i j e
    obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    have d := ((closed_period_iff h).mp q).2 b e.symm a.symm
    rw [v.apply i k,v.apply i j] at d
    rw [lineStarCore_next h p e a b]
    exact sub_eq_zero.mpr d.symm
  · intro q
    refine (closed_period_iff h).mpr ⟨p,?_⟩
    intro i j k e a b
    have d := q b.symm
    rw [lineStarCore_next h p b.symm a.symm e.symm,v.apply j k,v.apply i k] at d
    exact sub_eq_zero.mp d

end Conway99.Correspondence
