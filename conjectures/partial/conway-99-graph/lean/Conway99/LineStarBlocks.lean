module

public import Conway99.LineStarForms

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

def lineStarBlock (r : R) :
    Matrix V V ℚ →ₗ[ℚ] Matrix (Fin 7) (Fin 7) ℚ where
  toFun X := Matrix.of fun a b => (X x x + X x (r.pt b false) + X x (r.pt b true)) +
    (X (r.pt a false) x + X (r.pt a false) (r.pt b false) + X (r.pt a false) (r.pt b true)) +
    (X (r.pt a true) x + X (r.pt a true) (r.pt b false) + X (r.pt a true) (r.pt b true))
  map_add' X Y := by ext a b; simp only [Matrix.add_apply, of_apply]; ring
  map_smul' t X := by ext a b; simp only [Matrix.smul_apply, of_apply,smul_eq_mul,RingHom.id_apply]; ring

lemma lineStarBlock_apply (r : R) (X : Matrix V V ℚ) (a b : Fin 7) :
    lineStarBlock r X a b = (X x x + X x (r.pt b false) + X x (r.pt b true)) +
    (X (r.pt a false) x + X (r.pt a false) (r.pt b false) + X (r.pt a false) (r.pt b true)) +
    (X (r.pt a true) x + X (r.pt a true) (r.pt b false) + X (r.pt a true) (r.pt b true)) := rfl

lemma lineStarBlock_symm (r : R) (s : X.IsSymm) : (lineStarBlock r X).IsSymm := by
  ext a b
  rw [transpose_apply,lineStarBlock_apply,lineStarBlock_apply]
  rw [s.apply x (r.pt b false),s.apply x (r.pt b true),
    s.apply x (r.pt a false),s.apply x (r.pt a true),
    s.apply (r.pt a false) (r.pt b false),s.apply (r.pt a true) (r.pt b false),
    s.apply (r.pt a false) (r.pt b true),s.apply (r.pt a true) (r.pt b true)]
  ring

lemma lineStarBlock_sum (r : R) (X : Matrix V V ℚ) (a : Fin 7) :
    ∑ b, lineStarBlock r X a b = 7 * (X x x + X (r.pt a false) x + X (r.pt a true) x) +
      (X * A) x x + (X * A) (r.pt a false) x + (X * A) (r.pt a true) x := by
  have H (i : V) :
      ∑ b, (X i x + X i (r.pt b false) + X i (r.pt b true)) = 7 * X i x + (X * A) i x := by
    simp_rw [add_assoc]
    rw [sum_add_distrib,lineStar_neighbors r (X i),← _root_.SimpleGraph.mul_adjMatrix_apply,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  simp_rw [lineStarBlock_apply]
  rw [sum_add_distrib,sum_add_distrib,H,H,H]
  ring

lemma lineStarBlock_diag (r : R) (s : X.IsSymm) (d : ∀ i, X i i = 0) (a : Fin 7) :
    lineStarBlock r X a a = 2 * (X (r.pt a false) x + X (r.pt a true) x +
      X (r.pt a false) (r.pt a true)) := by
  rw [lineStarBlock_apply,d,d,d,s.apply (r.pt a false) x,s.apply (r.pt a true) x,
    s.apply (r.pt a false) (r.pt a true)]
  ring

end Conway99.Correspondence
