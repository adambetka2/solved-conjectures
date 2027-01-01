module

public import Conway99.FaceWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def binaryCast := Int.castRingHom (ZMod 2)

lemma odd_cast {a : ℤ} (e : binaryCast a = 1) : Odd a := by
  have q : (a : ZMod 2) = ((1 : ℤ) : ZMod 2) := e.trans (Int.cast_one.symm)
  have p := ((ZMod.intCast_eq_intCast_iff a 1 2).mp q).eq
  simpa [Int.odd_iff] using p

lemma red_square (h : G.IsSRGWith 99 14 1 2) :
    binaryCast.mapMatrix (Matrix.of (edge G)) * binaryCast.mapMatrix (Matrix.of (edge G)) =
      binaryCast.mapMatrix (Matrix.of (edge G)) := by
  rw [← map_mul,adj_square h,map_sub,map_add,map_nsmul,map_nsmul,map_one]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
  simp only [nsmul_eq_mul,
    show (↑(12 : ℕ) : ZMod 2) = 0 by decide,show (↑(2 : ℕ) : ZMod 2) = 0 by decide,
    zero_mul,zero_add,zero_sub,ZMod.neg_eq_self_mod_two]

lemma red_lift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    binaryCast.mapMatrix (liftThree G) = binaryCast.mapMatrix (Matrix.of (edge G)) := by
  rw [liftThree,map_sub,map_add,map_zsmul,map_zsmul,map_zsmul,map_one]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
  simp only [zsmul_eq_mul,
    show (↑(11 : ℤ) : ZMod 2) = 1 by decide,show (↑(44 : ℤ) : ZMod 2) = 0 by decide,
    show (↑(2 : ℤ) : ZMod 2) = 0 by decide,zero_mul,one_mul,sub_zero,add_zero]

lemma red_center (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    binaryCast.mapMatrix (center G) = 1 - binaryCast.mapMatrix (Matrix.of (edge G)) := by
  rw [center,map_sub,map_zsmul,map_one]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply]
  simp only [zsmul_eq_mul,
    show (↑(3 : ℤ) : ZMod 2) = 1 by decide,one_mul]

lemma Corners.red_compress (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G)) :
    binaryCast.mapMatrix (compress G (c.spin s)) = 1 := by
  have e : binaryCast.mapMatrix (c.spin s) = binaryCast.mapMatrix (Matrix.of (edge G)) :=
    c.spin_parity h s
  rw [compress,map_add,map_mul,map_mul,e,red_lift,red_square h,red_square h,red_center,sub_add_cancel]

lemma Corners.odd_det (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G)) :
    Odd (compress G (c.spin s)).det := by
  apply odd_cast
  rw [binaryCast.map_det,c.red_compress h,det_one]

omit [Fintype V] in
lemma lift_entry (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {i j : V} (ij : G.Adj i j) :
    liftThree G i j = 9 := by
  simp only [liftThree,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
  simp [ij.ne,constantMatrix,edge,ij]

omit [Fintype V] in
lemma lift_diagonal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    liftThree G i i = 42 := by
  simp only [liftThree,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
  simp [constantMatrix,edge]

lemma Corners.axis_pair (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    ((c.axis L)ᵀ * c.axis L) 1 0 = 2541 := by
  obtain ⟨a,b,d⟩ := c.sides L
  rw [axis,transpose_mul,lift_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (liftThree G),
    lift_square h,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  have e (i : V) : (liftThree G * c.directions L) i 0 = liftThree G i (c.x L) -
      liftThree G i (c.z L) := by
    rw [Matrix.mul_apply,sum_congr rfl fun j _ => mul_comm (liftThree G i j) _]
    exact pulse_sum (c.x L) (c.z L) (liftThree G i)
  rw [Matrix.mul_apply]
  change 77 * (∑ i, pulse (c.y L) (c.z L) i * (liftThree G * c.directions L) i 0) = 2541
  rw [pulse_sum,e,e,lift_entry G a.symm,lift_entry G d,lift_entry G b.symm,lift_diagonal]
  norm_num

lemma Corners.red_axis (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G))
    (L : Face G) : ((compress G (c.spin s)).adjugate * c.axis L).map binaryCast =
      (c.axis L).map binaryCast := by
  rw [Matrix.map_mul,← RingHom.mapMatrix_apply,binaryCast.map_adjugate,c.red_compress h,
    adjugate_one,Matrix.one_mul]

lemma Corners.odd_pivot (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G))
    (L : Face G) : Odd (pivot (compress G (c.spin s)) (c.axis L)) := by
  have q : ((c.axis L)ᵀ * ((compress G (c.spin s)).adjugate * c.axis L)).map binaryCast =
      ((c.axis L)ᵀ * c.axis L).map binaryCast := by
    rw [Matrix.map_mul,c.red_axis h,Matrix.map_mul]
  apply odd_cast
  have a := congrArg (fun M => M 1 0) q
  rw [Matrix.map_apply,Matrix.map_apply,c.axis_pair h] at a
  rw [pivot,Matrix.mul_assoc,a]
  decide

end Conway99.Transport
