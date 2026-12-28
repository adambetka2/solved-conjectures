module

public import Conway99.PlaneUpdate

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {W : Matrix V V ℤ} {U X : Matrix V (Fin 2) ℤ}

omit [Fintype V] in
lemma center_transpose (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (center G)ᵀ = center G := by
  rw [center,transpose_sub,transpose_smul,transpose_one]
  congr 1
  ext i j
  exact Rigidity.symm j i

omit [Fintype V] in
lemma lift_transpose (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (liftThree G)ᵀ = liftThree G := by
  have e : (Matrix.of (edge G))ᵀ = Matrix.of (edge G) := by
    ext i j
    exact Rigidity.symm j i
  rw [liftThree,transpose_sub,transpose_add,transpose_smul,transpose_smul,transpose_smul,transpose_one,e]
  rfl

lemma lift_center (h : G.IsSRGWith 99 14 1 2) : center G * liftThree G = 0 := by
  have a : Matrix.of (edge G) * constantMatrix V = (14 : ℤ) • constantMatrix V := by
    ext i j
    simp [Matrix.mul_apply,constantMatrix,degree h]
  simp only [liftThree,center,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    adj_square h,a]
  module

lemma center_lift (h : G.IsSRGWith 99 14 1 2) : liftThree G * center G = 0 := by
  have a := congrArg Matrix.transpose (lift_center h)
  rwa [transpose_mul,center_transpose,lift_transpose,transpose_zero] at a

lemma lift_square (h : G.IsSRGWith 99 14 1 2) : liftThree G * liftThree G = (77 : ℤ) • liftThree G := by
  have a : Matrix.of (edge G) * liftThree G = (3 : ℤ) • liftThree G := by
    have e := lift_center h
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at e
    exact (sub_eq_zero.mp e).symm
  have j : liftThree G * constantMatrix V = 0 := by
    ext x y
    simp only [liftThree,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
    simp [constantMatrix,Matrix.mul_apply,degree h,h.card]
  have k := congrArg Matrix.transpose j
  rw [transpose_mul,lift_transpose,transpose_zero,
    show (constantMatrix V)ᵀ = constantMatrix V from rfl] at k
  conv_lhs => lhs; unfold liftThree
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,a,Matrix.one_mul,k,smul_zero,sub_zero]
  module

lemma compress_neg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (w : Wᵀ = -W) :
    (compress G W)ᵀ = compress G (-W) := by
  simp only [compress,transpose_add,center_transpose,transpose_mul,lift_transpose,w,Matrix.mul_assoc]

lemma lift_commute (h : G.IsSRGWith 99 14 1 2) (W : Matrix V V ℤ) :
    liftThree G * compress G W = compress G W * liftThree G := by
  rw [compress,Matrix.mul_add,Matrix.add_mul,center_lift h,lift_center h,zero_add,zero_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,lift_square h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (liftThree G),
    lift_square h,Matrix.mul_smul]

lemma invert_action {M : Matrix V V ℤ} (d : M.det ≠ 0) (e : M * X = 0) : X = 0 := by
  have a := congrArg (fun Z => M.adjugate * Z) e
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_zero] at a
  exact (smul_eq_zero.mp a).resolve_left d

lemma image_action {M : Matrix V V ℤ} (U : Matrix V (Fin 2) ℤ) :
    M * (M.adjugate * U) = M.det • U := by
  rw [← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]

lemma plane_center (h : G.IsSRGWith 99 14 1 2) (d : (compress G W).det ≠ 0)
    (u : center G * U = 0) :
    center G * ((compress G W).adjugate * U) = 0 := by
  have a : compress G W * center G = center G * compress G W := by
    rw [compress,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc _ (liftThree G) (center G),center_lift h,Matrix.mul_zero,
      ← Matrix.mul_assoc (center G),← Matrix.mul_assoc (center G),lift_center h,Matrix.zero_mul,Matrix.zero_mul]
  apply invert_action d
  rw [← Matrix.mul_assoc,a,Matrix.mul_assoc,image_action,Matrix.mul_smul,u,smul_zero]

lemma plane_lift (h : G.IsSRGWith 99 14 1 2) (d : (compress G W).det ≠ 0)
    (u : liftThree G * U = (77 : ℤ) • U) :
    liftThree G * ((compress G W).adjugate * U) = (77 : ℤ) • ((compress G W).adjugate * U) := by
  apply sub_eq_zero.mp
  apply invert_action d
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← lift_commute h,Matrix.mul_assoc,image_action,Matrix.mul_smul,u,
    Matrix.mul_smul,image_action,smul_comm,sub_self]

lemma compressed_skew (h : G.IsSRGWith 99 14 1 2) (w : Wᵀ = -W)
    (d : (compress G W).det ≠ 0) (u : center G * U = 0) :
    (Uᵀ * (compress G W).adjugate * U)ᵀ = -(Uᵀ * (compress G W).adjugate * U) := by
  let M := compress G W
  let Y := M.adjugate * U
  have e : M * Y = M.det • U := image_action U
  have a : Mᵀ * Y = -(M * Y) := by
    have z : center G * Y = 0 := plane_center h d u
    unfold M
    rw [compress_neg G w,compress,compress,Matrix.add_mul,Matrix.add_mul,z,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,zero_add,zero_add]
  rw [Matrix.mul_assoc]
  change (Uᵀ * Y)ᵀ = -(Uᵀ * Y)
  apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℤ) d
  change M.det • (Uᵀ * Y)ᵀ = M.det • (-(Uᵀ * Y))
  rw [transpose_mul,transpose_transpose,← Matrix.mul_smul,← e,smul_neg,← Matrix.smul_mul,← transpose_smul,
    ← e,transpose_mul M Y,Matrix.mul_assoc Yᵀ Mᵀ Y,a,Matrix.mul_neg,neg_neg]

end Conway99.Transport
