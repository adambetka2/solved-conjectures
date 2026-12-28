module

public import Conway99.SingularPlane

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {T : Type*} [Fintype T] {Z : Matrix V T ℤ} {s : Finset (Face G)} {L : Face G} {a b : ℤ}

lemma top_zero (h : G.IsSRGWith 99 14 1 2) (z : center G * Z = 0) : constantMatrix V * Z = 0 := by
  have t : constantMatrix V * center G = (-11 : ℤ) • constantMatrix V := by
    have e : constantMatrix V * Matrix.of (edge G) = (14 : ℤ) • constantMatrix V := by
      ext i j
      simp only [Matrix.mul_apply,constantMatrix,Matrix.of_apply,one_mul,Matrix.smul_apply]
      rw [sum_congr rfl fun k _ => Rigidity.symm k j,degree h]
      norm_num
    rw [center,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,e]
    module
  have u := congrArg (fun M => M * Z) t
  simp only [Matrix.mul_assoc,z,Matrix.mul_zero,Matrix.smul_mul] at u
  exact (smul_eq_zero.mp u.symm).resolve_left (by decide)

lemma on_three (h : G.IsSRGWith 99 14 1 2) (z : center G * Z = 0) :
    liftThree G * Z = (77 : ℤ) • Z := by
  have j := top_zero h z
  rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at z
  rw [liftThree,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,j,smul_zero,sub_zero,← sub_eq_zero.mp z]
  module

lemma Corners.resolvent (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (z : center G * Z = 0) (k : liftThree G * c.hinge s L a b * Z = 0) :
    (a * c.volume s) • Z = (a-b) • (c.response s L * quarter * ((c.axis L)ᵀ * Z)) := by
  let M := compress G (c.spin s)
  have f : a • (M * Z) = (a-b) • (pencil (c.axis L) * Z) := by
    apply sub_eq_zero.mp
    have g : liftThree G * c.hinge s L a b * liftThree G * Z = 0 := by
      rw [Matrix.mul_assoc,on_three h z,Matrix.mul_smul,k,smul_zero]
    rw [hinge,← neg_sub a b,neg_smul,← sub_eq_add_neg,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,c.lift_form,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul] at g
    unfold M compress
    rw [Matrix.add_mul,z,zero_add]
    exact g
  have u := congrArg (fun N => M.adjugate * N) f
  simp only [Matrix.mul_smul,← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,
    Matrix.one_mul,pencil] at u
  rw [mul_smul,← Matrix.mul_assoc]
  exact u

lemma Corners.kernel_condition (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (ha : a ≠ 0) (n : Z ≠ 0) (z : center G * Z = 0)
    (k : liftThree G * c.hinge s L a b * Z = 0) :
    a * c.volume s = (a-b) * c.turn s L := by
  have r := c.resolvent h z k
  have p : (c.axis L)ᵀ * Z ≠ 0 := by
    intro w
    rw [w,Matrix.mul_zero,smul_zero] at r
    exact n ((smul_eq_zero.mp r).resolve_left (mul_ne_zero ha (odd_nonzero (c.odd_det h s))))
  have e := congrArg (fun U => (c.axis L)ᵀ * U) r
  simp only [Matrix.mul_smul,← Matrix.mul_assoc,c.response_pair h,Matrix.smul_mul,quarter_square,
    Matrix.neg_mul,Matrix.one_mul,smul_neg,neg_smul,neg_neg] at e
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show (a * c.volume s - (a-b) * c.turn s L) •
    ((c.axis L)ᵀ * Z) = 0 from ?_)).resolve_right p
  rw [sub_smul, mul_smul (a-b),sub_eq_zero]
  exact e

lemma Corners.kernel_plane (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (z : center G * Z = 0) (k : liftThree G * c.crossing s L * Z = 0) :
    c.turn s L • Z = c.response s L * quarter * ((c.axis L)ᵀ * Z) := by
  have r := c.resolvent h z (show liftThree G *
    c.hinge s L (c.turn s L) (c.turn s L - c.volume s) * Z = 0 from k)
  rw [sub_sub_cancel,mul_comm,mul_smul] at r
  exact smul_right_injective _ (odd_nonzero (c.odd_det h s)) r

lemma Corners.source_pair (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G))
    (L : Face G) : (77 : ℤ) • ((c.directions L)ᵀ * c.response s L) = (-c.turn s L) • quarter := by
  have p := c.response_pair h s L
  rwa [axis,transpose_mul,lift_transpose,Matrix.mul_assoc,c.response_lift h,Matrix.mul_smul] at p

lemma Corners.source_nonzero (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G))
    (L : Face G) {R : Matrix (Fin 2) T ℤ} (e : c.response s L * R = 0) : R = 0 := by
  have u := congrArg (fun N => (c.axis L)ᵀ * N) e
  simp only [← Matrix.mul_assoc,c.response_pair h,Matrix.smul_mul,Matrix.mul_zero] at u
  have v := (smul_eq_zero.mp u).resolve_left (neg_ne_zero.mpr (odd_nonzero (c.odd_pivot h s L)))
  have w := congrArg (fun N => quarter * N) v
  simpa only [← Matrix.mul_assoc,quarter_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_zero,
    neg_eq_zero] using w

end Conway99.Transport
