module

public import Conway99.LineStarMargins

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

local notation "B" => lineStarBlock r
local notation "H" => lineStarLoad r

def lineStarRaw (r : R) (t : ℚ) : Matrix V V ℚ →ₗ[ℚ] Matrix (Fin 7) (Fin 7) ℚ where
  toFun X := Matrix.of fun a b => lineStarBlock r (lineStarForm G X) a b +
    t * (lineStarBlock r X a b - (lineStarLoad r X a + lineStarLoad r X b) / 5)
  map_add' X Y := by
    ext a b
    simp only [map_add,Matrix.add_apply,Matrix.of_apply,Pi.add_apply]
    ring
  map_smul' c X := by
    ext a b
    simp only [map_smul,Matrix.smul_apply,Pi.smul_apply,Matrix.of_apply,smul_eq_mul,RingHom.id_apply]
    ring

def lineStarArray (r : R) (t : ℚ) : Matrix V V ℚ →ₗ[ℚ] Matrix (Fin 7) (Fin 7) ℚ where
  toFun X := Matrix.of fun a b => if a = b then 0 else lineStarRaw r t X a b
  map_add' X Y := by
    ext a b
    simp only [map_add,Matrix.add_apply,Matrix.of_apply]
    split <;> simp
  map_smul' c X := by
    ext a b
    simp only [map_smul,Matrix.smul_apply,Matrix.of_apply,RingHom.id_apply]
    split <;> simp

lemma lineStarRaw_apply (t : ℚ) (X : Matrix V V ℚ) (a b : Fin 7) :
    lineStarRaw r t X a b = B (F X) a b + t * (B X a b - (H X a + H X b) / 5) := rfl

lemma lineStarArray_apply (t : ℚ) (X : Matrix V V ℚ) (a b : Fin 7) :
    lineStarArray r t X a b = if a = b then 0 else lineStarRaw r t X a b := rfl

lemma lineStarArray_symm (r : R) (t : ℚ) (p : X ∈ P) :
    (lineStarArray r t X).IsSymm := by
  ext a b
  rw [transpose_apply,lineStarArray_apply,lineStarArray_apply]
  by_cases e : a = b
  · subst b; rfl
  · rw [ite_eq_right (Ne.symm e),ite_eq_right e,lineStarRaw_apply,lineStarRaw_apply,
      (lineStarBlock_symm r (lineStarForm_symm r.h p)).apply a b,
      (lineStarBlock_symm r ((dual_iff r.h).mp p.1.1).1).apply a b,add_comm (lineStarLoad r X b)]

lemma lineStarArray_diag (r : R) (t : ℚ) (X : Matrix V V ℚ) (a : Fin 7) :
    lineStarArray r t X a a = 0 := by
  rw [lineStarArray_apply,ite_eq_left rfl]

lemma lineStarArray_total (r : R) (t : ℚ) (p : X ∈ P) (a : Fin 7) :
    ∑ b, lineStarArray r t X a b =
      2 * (X * A) (r.pt a false) (r.pt a true) - lineStarLoad r X a := by
  have E : ∑ b, lineStarArray r t X a b =
      ∑ b, lineStarRaw r t X a b - lineStarRaw r t X a a := by
    have w := sum_erase_eq_sub (s := (univ : Finset (Fin 7)))
      (f := fun b => lineStarArray r t X a b) (mem_univ a)
    rw [lineStarArray_diag,sub_zero] at w
    rw [← w,← sum_erase_eq_sub (mem_univ a)]
    refine sum_congr rfl fun b hb => ?_
    rw [lineStarArray_apply,ite_eq_right (mem_erase.mp hb).1.symm]
  rw [E]
  simp_rw [lineStarRaw_apply]
  rw [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,lineStarBlock_total r p,
    lineStarBlock_load r p,lineStarLoad_total r p,lineStarBlock_edge r p,
    lineStarBlock_period r p]
  norm_num
  ring

end Conway99.Correspondence
