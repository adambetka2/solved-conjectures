module

public import Conway99.SphereInverse

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

def overlap (X Y : Matrix V V ℤ) := (X * Yᵀ).trace

section
omit [DecidableEq V]

lemma overlap_sum (X Y : Matrix V V ℤ) : overlap X Y = ∑ i, ∑ j, X i j * Y i j := by
  simp [overlap,Matrix.trace,Matrix.mul_apply]

lemma overlap_self (X : Matrix V V ℤ) : overlap X X = totalEnergy X := by
  simp only [overlap_sum,totalEnergy,energy,pow_two]

lemma overlap_symm (X Y : Matrix V V ℤ) : overlap X Y = overlap Y X := by
  rw [overlap,overlap,← Matrix.trace_transpose,transpose_mul,transpose_transpose]

lemma overlap_transpose (X Y : Matrix V V ℤ) : overlap Xᵀ Yᵀ = overlap X Y := by
  rw [overlap,transpose_transpose,Matrix.trace_mul_comm,← overlap_symm]
  rfl

lemma overlap_add (X Y Z : Matrix V V ℤ) :
    overlap (X+Y) Z = overlap X Z + overlap Y Z := by
  simp only [overlap,Matrix.add_mul,Matrix.trace_add]

lemma overlap_add_right (X Y Z : Matrix V V ℤ) :
    overlap X (Y+Z) = overlap X Y + overlap X Z := by
  simp only [overlap,Matrix.transpose_add,Matrix.mul_add,Matrix.trace_add]

lemma overlap_sub (X Y Z : Matrix V V ℤ) :
    overlap (X-Y) Z = overlap X Z - overlap Y Z := by
  simp only [overlap,Matrix.sub_mul,Matrix.trace_sub]

lemma overlap_sub_right (X Y Z : Matrix V V ℤ) :
    overlap X (Y-Z) = overlap X Y - overlap X Z := by
  simp only [overlap,Matrix.transpose_sub,Matrix.mul_sub,Matrix.trace_sub]

lemma overlap_scale (a : ℤ) (X Y : Matrix V V ℤ) :
    overlap (a • X) Y = a * overlap X Y := by
  simp only [overlap,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

lemma overlap_scale_right (a : ℤ) (X Y : Matrix V V ℤ) :
    overlap X (a • Y) = a * overlap X Y := by
  simp only [overlap,Matrix.transpose_smul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

lemma overlap_zero (X : Matrix V V ℤ) : overlap X 0 = 0 := by
  simp [overlap]

lemma overlap_nonneg (X : Matrix V V ℤ) : 0 ≤ overlap X X := by
  rw [overlap_self]
  exact sum_nonneg fun _ _ => energy_nonneg _

lemma overlap_pos (x : X ≠ 0) : 0 < overlap X X := by
  refine lt_of_le_of_ne (overlap_nonneg X) fun w => x ?_
  rw [overlap_self] at w
  have t := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ (univ : Finset V)) =>
      energy_nonneg (X i)).mp w.symm
  ext i j
  exact congrFun (energy_zero.mp (t i (mem_univ i))) j

lemma overlap_edge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℤ) :
    overlap (X * Matrix.of (edge G)) Y = overlap X (Y * Matrix.of (edge G)) := by
  rw [overlap,overlap,transpose_mul,edge_transpose,Matrix.mul_assoc]

end

lemma overlap_remote (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℤ) :
    overlap (remote G X) Y = overlap X (remote G Y) := by
  rw [overlap_sum,overlap_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [remote,Matrix.of_apply]
  split <;> simp

lemma SphereField.product (p : SphereField G X) (Y : Matrix V V ℤ) :
    overlap X (sphere G Y) = overlap X (Y * Matrix.of (Rigidity.edge G)) := by
  rw [sphere,← overlap_remote,p.1]

lemma SphereField.self_adjoint (p : SphereField G X) (q : SphereField G Y) :
    overlap (sphere G X) Y = overlap X (sphere G Y) := by
  rw [overlap_symm,q.product,overlap_symm,overlap_edge,p.product]

lemma SphereField.transverse_adjoint (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2)
    (q : SphereField G Y) : overlap (transverse G X) Y = overlap X (transverse G Y) := by
  rw [transverse,transverse,overlap_add,overlap_add_right,overlap_scale,overlap_scale_right,
    (p.step h).self_adjoint q,p.self_adjoint (q.step h),p.self_adjoint q]

end Conway99.Transport

