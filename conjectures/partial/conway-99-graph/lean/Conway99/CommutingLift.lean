module

public import Conway99.LiftAction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def Corners.extension (c : Corners G) (s : Finset (Face G)) (L : Face G) :=
  (12 : ℤ) • c.form L + pencil (cornerLift (c.transfer s L))

omit [Fintype V] [DecidableEq V] in
lemma edge_transpose (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (Matrix.of (edge G))ᵀ = Matrix.of (edge G) := by
  ext i j
  exact Rigidity.symm j i

lemma Corners.right_inverse (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    (cornerLift (c.transfer s L))ᵀ * Matrix.of (edge G) =
      (12 : ℤ) • (c.directions L)ᵀ := by
  have t := congrArg Matrix.transpose (c.lift_inverse h s L).2
  rwa [transpose_mul,edge_transpose,transpose_smul] at t

lemma Corners.conjugate (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    Matrix.of (edge G) * pencil (cornerLift (c.transfer s L)) * Matrix.of (edge G) =
      (144 : ℤ) • c.form L := by
  rw [pencil,← Matrix.mul_assoc,← Matrix.mul_assoc,(c.lift_inverse h s L).2,
    Matrix.mul_assoc _ (cornerLift (c.transfer s L))ᵀ,c.right_inverse h,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rfl

theorem Corners.extension_commutes (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    Matrix.of (edge G) * c.extension s L = c.extension s L * Matrix.of (edge G) := by
  have t : Matrix.of (edge G) * c.directions L = cornerLift (c.transfer s L) - c.directions L :=
    by rw [c.transfer_read h,add_sub_cancel_right]
  have u := congrArg Matrix.transpose t
  rw [transpose_mul,edge_transpose,transpose_sub] at u
  rw [extension,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,form,pencil,pencil,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,t,← Matrix.mul_assoc _ _ (cornerLift (c.transfer s L))ᵀ,
    ← Matrix.mul_assoc (Matrix.of (edge G)),(c.lift_inverse h s L).2,
    Matrix.mul_assoc _ (c.directions L)ᵀ,u,Matrix.mul_assoc _ (cornerLift (c.transfer s L))ᵀ,
    c.right_inverse h,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  module

lemma Corners.extension_skew (c : Corners G) (s : Finset (Face G)) (L : Face G) :
    (c.extension s L)ᵀ = -c.extension s L := by
  rw [extension,form,transpose_add,transpose_smul,pencil_transpose,pencil_transpose,smul_neg,neg_add]

theorem Corners.extension_link (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) {x u y v : V}
    (a : x ∈ L.val) (b : u ∈ L.val) (q : circuit G x u y v) :
    c.extension s L x u = 12 * c.form L x u ∧ c.extension s L v y = c.form L x u := by
  have p := (c.recovers h s L x u y v a b q).2
  have z : (cornerLift (c.transfer s L)).row x = 0 := by
    funext j
    rw [c.transfer_read h,Matrix.row_apply,Matrix.add_apply,c.row_inside a,neg_add_cancel]
    rfl
  have f : v ∉ L.val := fun k => q.rot.missing h (side_mem b k q.2.1)
  have r : c.form L v y = 0 := by
    simp [form,pencil_value,c.directions_out f]
  simp only [extension,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,p,r,mul_zero,zero_add]
  rw [pencil_value,z]
  simp

end Conway99.Transport

