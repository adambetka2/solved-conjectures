module

public import Conway99.LineStarBlocks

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

def lineStarLoad (r : R) : Matrix V V ℚ →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun X a := (X * A) (r.pt a false) x + (X * A) (r.pt a true) x
  map_add' X Y := by ext a; simp only [Matrix.add_mul,Matrix.add_apply,Pi.add_apply]; ring
  map_smul' t X := by
    ext a
    simp only [Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma lineStarLoad_apply (r : R) (X : Matrix V V ℚ) (a : Fin 7) :
    lineStarLoad r X a = (X * A) (r.pt a false) x + (X * A) (r.pt a true) x := rfl

lemma lineStarLoad_total (r : R) (p : X ∈ P) :
    ∑ a, lineStarLoad r X a = 0 := by
  have s := dual_product_symm r.h p.1.1
  have e : (X * A * A) x x = 0 := by
    rw [Matrix.mul_assoc,adjMatrix_sq_rat r.h]
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      centered_rows r.h p.1,smul_zero,add_zero,Matrix.sub_apply,Matrix.smul_apply,
      dual_product_diag r.h p.1.1,((dual_iff r.h).mp p.1.1).2.1,smul_zero,sub_zero]
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,← lineStar_neighbors r] at e
  simpa only [lineStarLoad_apply,s.apply x] using e

lemma lineStar_pair (r : R) (a : Fin 7) : G.Adj (r.pt a false) (r.pt a true) :=
  r.flip a false

lemma lineStarBlock_period (r : R) (p : X ∈ P) (a : Fin 7) :
    lineStarBlock r X a a = 0 := by
  obtain ⟨s,d,e,_⟩ := (dual_iff r.h).mp p.1.1
  rw [lineStarBlock_diag r s d,e (r.touch a false).symm,e (r.touch a true).symm,
    e (lineStar_pair r a)]
  ring

lemma lineStarBlock_load (r : R) (p : X ∈ P) (a : Fin 7) :
    ∑ b, lineStarBlock r X a b = lineStarLoad r X a := by
  obtain ⟨_,d,e,_⟩ := (dual_iff r.h).mp p.1.1
  rw [lineStarBlock_sum,lineStarLoad_apply,d,e (r.touch a false).symm,
    e (r.touch a true).symm,dual_product_diag r.h p.1.1]
  ring

lemma lineStarBlock_edge (r : R) (p : X ∈ P) (a : Fin 7) :
    lineStarBlock r (F X) a a =
      -2 * (lineStarLoad r X a + (X * A) (r.pt a false) (r.pt a true)) := by
  rw [lineStarBlock_diag r (lineStarForm_symm r.h p) (lineStarForm_diag r.h p),
    lineStarLoad_apply,lineStarForm_edge r.h p (r.touch a false).symm,
    lineStarForm_edge r.h p (r.touch a true).symm,lineStarForm_edge r.h p (lineStar_pair r a)]
  ring

lemma lineStarBlock_total (r : R) (p : X ∈ P) (a : Fin 7) :
    ∑ b, lineStarBlock r (F X) a b = -3 * lineStarLoad r X a := by
  rw [lineStarBlock_sum,lineStarForm_eigen r.h p,lineStarLoad_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,lineStarForm_diag r.h p,
    lineStarForm_edge r.h p (r.touch a false).symm,
    lineStarForm_edge r.h p (r.touch a true).symm]
  ring

end Conway99.Correspondence
