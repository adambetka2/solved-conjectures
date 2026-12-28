module

public import Conway99.SphereEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

structure CyclicField (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℤ) : Prop where
  field : EdgeField G W
  skew : Wᵀ = -W
  cyclic : pairError G W = 0

variable {W : Matrix V V ℤ}

lemma CyclicField.expand (p : CyclicField G W) :
    sphere G W = W * Matrix.of (edge G) + W := by
  have t := p.cyclic
  rw [pairError,inward] at t
  exact sub_eq_zero.mp (by rw [add_sub_right_comm]; exact t) |>.symm

lemma CyclicField.action (p : CyclicField G W) (h : G.IsSRGWith 99 14 1 2) :
    sphere G W * Matrix.of (edge G) = (12 : ℤ) • W := by
  rw [p.expand,centered_product h p.field.2]

lemma CyclicField.kernel (p : CyclicField G W) (h : G.IsSRGWith 99 14 1 2) :
    sphere G (sphere G W) = 0 := by
  change remote G (sphere G W * Matrix.of (edge G)) = 0
  rw [p.action h,remote_scale,p.field.remote_zero,smul_zero]

lemma CyclicField.transpose (p : CyclicField G W) :
    (sphere G W)ᵀ = -(Matrix.of (edge G) * W + W) := by
  rw [p.expand,transpose_add,transpose_mul,edge_transpose,p.skew,Matrix.mul_neg,neg_add]

lemma CyclicField.outer (p : CyclicField G W) : SphereField G (sphere G W)ᵀ := by
  refine ⟨?_,?_⟩
  · rw [remote_transpose,sphere,remote_remote]
  rw [p.transpose,Matrix.neg_mul,Matrix.add_mul,Matrix.mul_assoc,p.field.2,
    Matrix.mul_zero,add_zero,neg_zero]

lemma CyclicField.size (p : CyclicField G W) (h : G.IsSRGWith 99 14 1 2) :
    overlap (sphere G W)ᵀ (sphere G W)ᵀ = 12 * overlap W W := by
  have t : overlap (sphere G W) W = 0 := by rw [sphere,overlap_remote,p.field.remote_zero,overlap_zero]
  rw [overlap_transpose]
  conv_lhs => rhs; rw [p.expand]
  rw [overlap_add_right,t,add_zero,← overlap_edge,p.action h,overlap_scale]

lemma CyclicField.symmetric (p : CyclicField G W) :
    (sphere G W)ᵀ + sphere G W = W * Matrix.of (edge G) - Matrix.of (edge G) * W := by
  rw [p.transpose,p.expand]
  module

lemma CyclicField.law (p : CyclicField G W) (h : G.IsSRGWith 99 14 1 2) :
    Matrix.of (edge G) * ((sphere G W)ᵀ + sphere G W) +
      ((sphere G W)ᵀ + sphere G W) * Matrix.of (edge G) =
        -((sphere G W)ᵀ + sphere G W) := by
  have a := congrArg Matrix.transpose (p.action h)
  rw [transpose_mul,edge_transpose,transpose_smul,p.skew,smul_neg] at a
  rw [Matrix.mul_add,Matrix.add_mul,a,p.action h,p.transpose,p.expand,
    Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  module

lemma CyclicField.spread_remote (p : CyclicField G W) :
    remote G (spread G W) = -((sphere G W)ᵀ + sphere G (sphere G W)ᵀ) := by
  have a : (Matrix.of (edge G) + 1) * W = -(sphere G W)ᵀ := by
    rw [Matrix.add_mul,Matrix.one_mul,p.transpose,neg_neg]
  rw [spread,a,Matrix.mul_add,Matrix.mul_one,Matrix.neg_mul,← neg_add,remote_neg,remote_add,
    p.outer.1,add_comm]
  rfl

end Conway99.Transport

