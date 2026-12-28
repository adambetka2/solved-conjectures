module

public import Conway99.SphereProduct

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

lemma centered_square (h : G.IsSRGWith 99 14 1 2) (z : X * constantMatrix V = 0) :
    overlap (X * Matrix.of (edge G)) (X * Matrix.of (edge G)) =
      12 * overlap X X - overlap X (X * Matrix.of (edge G)) := by
  have t := centered_product h z
  rw [Matrix.add_mul] at t
  rw [overlap_edge,eq_sub_of_add_eq t,overlap_sub_right,overlap_scale_right]

lemma centered_gap (h : G.IsSRGWith 99 14 1 2) (z : X * constantMatrix V = 0) :
    0 ≤ 3 * overlap X X - overlap X (X * Matrix.of (edge G)) := by
  have a := overlap_nonneg ((3:ℤ) • X - X * Matrix.of (edge G))
  simp only [overlap_sub,overlap_sub_right,overlap_scale,overlap_scale_right,
    centered_square h z,overlap_symm (X * Matrix.of (edge G)) X] at a
  linarith

theorem SphereField.positive (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    overlap (transverse G X) (transverse G X) ≤ 15 * overlap X (transverse G X) := by
  have v := p.cross h
  have a := congrArg (fun M => overlap (transverse G X) M) (p.inverse h)
  simp only [overlap_scale_right,overlap_add_right,overlap_sub_right,
    p.transverse_adjoint h ((p.local_edge h).fields h).2,(p.local_edge h).cross_zero h,
    overlap_zero,add_zero,v.product,overlap_symm (transverse G X) X] at a
  linarith [centered_gap h v.2]

theorem exchange_strict (h : G.IsSRGWith 99 14 1 2) (p : SphereField G K)
    (s : Kᵀ = K) (e : Matrix.of (edge G) * K + K * Matrix.of (edge G) = -K)
    (n : K ≠ 0) : 0 < overlap K (transverse G K) := by
  have v : transverse G K ≠ 0 := fun t => n (transverse_rigidity h p s e t)
  linarith [overlap_pos v,p.positive h]

lemma SphereField.transverse_cost (p : SphereField G X) (h : G.IsSRGWith 99 14 1 2) :
    overlap X (transverse G X) = overlap (X + sphere G X) (X + sphere G X) - overlap X X := by
  rw [transverse,overlap_add_right,overlap_scale_right,← p.self_adjoint (p.step h)]
  simp only [overlap_add,overlap_add_right,p.self_adjoint p]
  ring

lemma SphereField.kernel_offset (p : SphereField G X) (q : SphereField G Y)
    (h : G.IsSRGWith 99 14 1 2) (z : sphere G Y = 0) :
    overlap (X+Y) (transverse G (X+Y)) = overlap X (transverse G X) := by
  have a : transverse G (X+Y) = transverse G X := by
    rw [transverse,transverse,sphere_add,z,add_zero]
  have b : transverse G Y = 0 := by rw [transverse,z,sphere_zero,smul_zero,add_zero]
  rw [a,overlap_add,← q.transverse_adjoint h p,b,overlap_symm 0,overlap_zero,add_zero]

end Conway99.Transport

