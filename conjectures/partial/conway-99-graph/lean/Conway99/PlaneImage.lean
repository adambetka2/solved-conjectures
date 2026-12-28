module

public import Conway99.PlaneKernel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {T : Type*} [Fintype T]

lemma Corners.directions_zero (c : Corners G) (L : Face G) :
    constantMatrix V * c.directions L = 0 := by
  ext i j
  have p (a b : V) : ∑ k, pulse a b k = 0 := by
    simpa using pulse_sum a b (fun _ => 1)
  fin_cases j <;> simp [Matrix.mul_apply,constantMatrix,directions,p]

lemma Corners.spin_zero (c : Corners G) (s : Finset (Face G)) :
    constantMatrix V * c.spin s = 0 := by
  rw [spin,Matrix.mul_sum]
  refine sum_eq_zero fun L _ => ?_
  split <;> simp only [form,pencil,Matrix.mul_neg,← Matrix.mul_assoc,
    c.directions_zero,Matrix.zero_mul,neg_zero]

def Corners.transfer (c : Corners G) (s : Finset (Face G)) (L : Face G) :=
  (77 : ℤ) • (c.spin s * c.response s L) - c.volume s • c.directions L

lemma Corners.transfer_zero (c : Corners G) (s : Finset (Face G)) (L : Face G) :
    constantMatrix V * c.transfer s L = 0 := by
  rw [transfer,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,
    c.spin_zero,c.directions_zero,Matrix.zero_mul,smul_zero,smul_zero,sub_zero]

lemma Corners.transfer_annihilated (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) : liftThree G * c.transfer s L = 0 := by
  have e := c.response_action h s L
  rw [Matrix.mul_assoc,c.response_lift h,Matrix.mul_smul,axis] at e
  rw [transfer,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,e,sub_self]

lemma Corners.transfer_eigen (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    Matrix.of (edge G) * c.transfer s L = (-4 : ℤ) • c.transfer s L := by
  have e := c.transfer_annihilated h s L
  rw [liftThree,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,c.transfer_zero,smul_zero,sub_zero] at e
  ext i j
  have z := congrArg (fun M => M i j) e
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at z ⊢
  omega

lemma Corners.hinge_action (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    (77 : ℤ) • (c.crossing s L * c.response s L) = c.turn s L • c.transfer s L := by
  have p : (77 : ℤ) • (c.form L * c.response s L) = c.turn s L • c.directions L := by
    rw [form,pencil,Matrix.mul_assoc,← Matrix.mul_smul,c.source_pair h,
      Matrix.mul_smul,Matrix.mul_assoc,quarter_square,Matrix.mul_neg,Matrix.mul_one,
      smul_neg,neg_smul,neg_neg]
  rw [crossing,hinge,sub_right_comm,sub_self,zero_sub,neg_smul,← sub_eq_add_neg,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.smul_mul,smul_sub,smul_comm (77:ℤ) (c.volume s),p,transfer,
    smul_sub,smul_comm (77:ℤ) (c.turn s L),smul_comm (c.volume s)]

lemma Corners.transfer_parity (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) : (c.transfer s L).map binaryCast =
      ((Matrix.of (edge G) - 1) * c.directions L).map binaryCast := by
  have e : (c.response s L).map binaryCast = (c.axis L).map binaryCast := c.red_axis h s L
  have a : (c.spin s).map binaryCast = binaryCast.mapMatrix (Matrix.of (edge G)) :=
    c.spin_parity h s
  have t : binaryCast (c.volume s) = 1 := by
    rw [volume,binaryCast.map_det,c.red_compress h,det_one]
  rw [transfer,Matrix.map_sub binaryCast (map_sub binaryCast),cast_scale,cast_scale,t,
    show binaryCast 77 = 1 by decide,one_smul,one_smul,Matrix.map_mul,a,e,axis,Matrix.map_mul,
    ← RingHom.mapMatrix_apply,red_lift,← Matrix.mul_assoc,red_square h,Matrix.sub_mul,
    Matrix.one_mul,Matrix.map_sub binaryCast (map_sub binaryCast),Matrix.map_mul]
  rfl

end Conway99.Transport
