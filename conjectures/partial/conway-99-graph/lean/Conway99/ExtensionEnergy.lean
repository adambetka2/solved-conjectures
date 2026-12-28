module

public import Conway99.SparseSkew

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

variable {W : Matrix V V ℤ}

def completion (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℤ) :=
  (12 : ℤ) • W + spread G W

lemma CyclicField.commutes (p : CyclicField G W) (h : G.IsSRGWith 99 14 1 2) :
    Matrix.of (edge G) * completion G W = completion G W * Matrix.of (edge G) := by
  have t := congrArg Matrix.transpose (p.action h)
  rw [transpose_mul,edge_transpose,transpose_smul,p.skew,p.transpose,
    Matrix.mul_neg,smul_neg,neg_inj] at t
  have u : W * (Matrix.of (edge G) + 1) * Matrix.of (edge G) = (12 : ℤ) • W := by
    rw [Matrix.mul_add,Matrix.mul_one,← p.expand,p.action h]
  have v : Matrix.of (edge G) * ((Matrix.of (edge G) + 1) * W) = (12 : ℤ) • W := by
    rw [Matrix.add_mul,Matrix.one_mul,t]
  have a : Matrix.of (edge G) * spread G W = ((12 : ℤ) • W) * (Matrix.of (edge G) + 1) := by
    rw [spread,← Matrix.mul_assoc,v]
  have b : spread G W * Matrix.of (edge G) = (Matrix.of (edge G) + 1) * ((12 : ℤ) • W) := by
    rw [spread,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc W,u]
  rw [completion,Matrix.add_mul,Matrix.mul_add,a,b,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one,Matrix.one_mul]
  module

lemma CyclicField.completion_remote (p : CyclicField G W) :
    remote G (completion G W) = remote G (spread G W) := by
  rw [completion,remote_add,remote_scale,p.field.remote_zero,smul_zero,zero_add]

theorem CyclicField.extension_cost (p : CyclicField G W) (h : G.IsSRGWith 99 14 1 2) :
    totalEnergy (remote G (spread G W)) =
      12 * totalEnergy W +
      overlap (W * Matrix.of (edge G) - Matrix.of (edge G) * W)
        (transverse G (W * Matrix.of (edge G) - Matrix.of (edge G) * W)) := by
  rw [← p.symmetric,p.outer.kernel_offset (p.field.fields h).2 h (p.kernel h),
    p.outer.transverse_cost h,p.size h,overlap_self W,← overlap_self,p.spread_remote]
  have t (M : Matrix V V ℤ) : overlap (-M) (-M) = overlap M M := by
    simp [overlap]
  rw [t]
  ring

theorem strict_extension (h : G.IsSRGWith 99 14 1 2) : StrictExtension G := by
  intro W t s z n
  have p : CyclicField G W := ⟨t,s,z⟩
  have a : ((sphere G W)ᵀ + sphere G W)ᵀ = (sphere G W)ᵀ + sphere G W := by
    rw [transpose_add,transpose_transpose,add_comm]
  have e := exchange_strict h (p.outer.add (p.field.fields h).2) a (p.law h)
    (by rw [p.symmetric]; exact sub_ne_zero.mpr n)
  rw [p.extension_cost h,← p.symmetric]
  exact lt_add_of_pos_right _ e

theorem extension_energy (h : G.IsSRGWith 99 14 1 2) (p : CyclicField G W) (n : W ≠ 0) :
    Matrix.of (edge G) * completion G W = completion G W * Matrix.of (edge G) ∧
    12 * totalEnergy W < totalEnergy (remote G (completion G W)) := by
  refine ⟨p.commutes h,?_⟩
  rw [p.completion_remote]
  exact strict_extension h W p.field p.skew p.cyclic fun t => n (sparse_skew h p.skew p.field.1 t)

end Conway99.Transport

