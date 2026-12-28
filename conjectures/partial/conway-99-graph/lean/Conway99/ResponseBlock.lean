module

public import Conway99.LinkedArea

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {s : Finset (Face G)} {L M : Face G}

lemma Corners.block_reverse (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (M L : Face G) : c.block s L M = -(c.block s M L)ᵀ := by
  have t := congrArg Matrix.transpose (c.response_action h s M)
  simp only [transpose_mul,lift_transpose,c.spin_skew,Matrix.neg_mul,Matrix.mul_neg,
    transpose_smul,Matrix.mul_assoc] at t
  have q := congrArg (fun N => N * c.response s L) t
  simp only [Matrix.neg_mul,Matrix.mul_assoc,Matrix.smul_mul] at q
  have e := c.response_action h s L
  simp only [Matrix.mul_assoc] at e
  rw [e,Matrix.mul_smul] at q
  apply smul_right_injective _ (show c.volume s ≠ 0 from odd_nonzero (c.odd_det h s))
  dsimp only
  rw [block,block,transpose_mul,transpose_transpose,smul_neg]
  have z := congrArg Matrix.transpose q
  simp only [transpose_smul,transpose_mul,transpose_transpose,transpose_neg] at z
  exact neg_eq_iff_eq_neg.mp z

lemma Corners.coupling_symm (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L M : Face G) : c.coupling s L M = c.coupling s M L := by
  rw [coupling,coupling,c.block_reverse h s L M,det_neg,det_transpose,Fintype.card_fin]
  ring

lemma plane_area (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Bᵀ * quarter * B = B.det • quarter := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarter,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring

lemma Corners.block_pencil (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L M : Face G) :
    c.block s L M * quarter * c.block s M L = -(c.coupling s L M) • quarter := by
  rw [c.block_reverse h s M L,Matrix.neg_mul,Matrix.neg_mul,plane_area,neg_smul,coupling]

lemma Corners.block_change (c : Corners G) (e : M ∉ s) (N L : Face G) :
    c.volume s • c.block (insert M s) N L =
      c.volume (insert M s) • c.block s N L +
      (2 : ℤ) • (c.block s N M * quarter * c.block (insert M s) M L) := by
  have a : compress G (c.spin (insert M s)) * c.response (insert M s) L =
      c.volume (insert M s) • c.axis L := image_action _
  rw [c.compress_flip e,Matrix.sub_mul,Matrix.smul_mul,sub_eq_iff_eq_add] at a
  have b := congrArg (fun R => (compress G (c.spin s)).adjugate * R) a
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_smul] at b
  have t := congrArg (fun R => (c.axis N)ᵀ * R) b
  simp only [pencil,response,Matrix.mul_smul,Matrix.mul_add,← Matrix.mul_assoc] at t
  simp only [volume,block,response,← Matrix.mul_assoc]
  exact t

lemma Corners.block_scale_flip (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (e : M ∉ s) (L : Face G) :
    (c.volume s - 2 * c.turn s M) • c.block (insert M s) M L =
      c.volume (insert M s) • c.block s M L := by
  have d : c.block s M M = (-c.turn s M) • quarter := c.response_pair h s M
  have a := c.block_change e M L
  rw [d,Matrix.smul_mul,quarter_square,smul_neg,neg_smul,neg_neg,Matrix.smul_mul,
    Matrix.one_mul] at a
  rw [sub_smul,mul_smul,a,add_sub_cancel_right]

end Conway99.Transport

