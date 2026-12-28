module

public import Conway99.TriangleReversal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {s : Finset (Face G)} {L : Face G}

def Corners.response (c : Corners G) (s : Finset (Face G)) (L : Face G) :=
  (compress G (c.spin s)).adjugate * c.axis L

def Corners.crossing (c : Corners G) (s : Finset (Face G)) (L : Face G) :=
  c.hinge s L (c.turn s L) (c.turn s L - c.volume s)

lemma Corners.response_center (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) : center G * c.response s L = 0 :=
  plane_center h (odd_nonzero (c.odd_det h s)) (c.axis_center h L)

lemma Corners.response_lift (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    liftThree G * c.response s L = (77 : ℤ) • c.response s L :=
  plane_lift h (odd_nonzero (c.odd_det h s)) (c.lift_axis h L)

lemma Corners.response_pair (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    (c.axis L)ᵀ * c.response s L = (-c.turn s L) • quarter := by
  rw [response,← Matrix.mul_assoc]
  exact plane_skew _ (compressed_skew h (c.spin_skew s)
    (odd_nonzero (c.odd_det h s)) (c.axis_center h L))

lemma Corners.response_action (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    liftThree G * c.spin s * liftThree G * c.response s L = c.volume s • c.axis L := by
  have a : compress G (c.spin s) * c.response s L = c.volume s • c.axis L := image_action _
  rwa [compress,Matrix.add_mul,c.response_center h,zero_add] at a

lemma Corners.pencil_action (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    pencil (c.axis L) * c.response s L = c.turn s L • c.axis L := by
  rw [pencil,Matrix.mul_assoc,c.response_pair h,Matrix.mul_smul,Matrix.mul_assoc,
    quarter_square,Matrix.mul_neg,Matrix.mul_one,smul_neg,neg_smul,neg_neg]

lemma Corners.response_zero (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) : liftThree G * c.crossing s L * c.response s L = 0 := by
  have a : liftThree G * c.crossing s L * liftThree G * c.response s L = 0 := by
    rw [crossing,hinge,sub_right_comm,sub_self,zero_sub,neg_smul,← sub_eq_add_neg,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.smul_mul,c.lift_form,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
      c.response_action h,c.pencil_action h,smul_comm,sub_self]
  rw [Matrix.mul_assoc,c.response_lift h,Matrix.mul_smul] at a
  exact (smul_eq_zero.mp a).resolve_left (by norm_num)

theorem singular_plane (h : G.IsSRGWith 99 14 1 2) (c : Corners G) : SingularPlane c := by
  obtain ⟨s,L,e,j⟩ := c.reversal h
  have a : Odd (c.turn s L) := c.odd_pivot h s L
  have d : Odd (c.volume s) := c.odd_det h s
  refine ⟨s,L,c.turn s L,c.turn s L - c.volume s,c.response s L,e,a,?_,j,?_,
    c.response_zero h s L,c.response_pair h s L,?_⟩
  · rw [Int.odd_iff] at a d
    rw [Int.even_iff]
    omega
  · have u := c.response_center h s L
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at u
    exact (sub_eq_zero.mp u).symm
  · have u : (c.response s L).map binaryCast = (c.axis L).map binaryCast := c.red_axis h s L
    change (c.response s L * (c.response s L)ᵀ).map binaryCast =
      (c.axis L * (c.axis L)ᵀ).map binaryCast
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.transpose_map,u]

theorem singular_exists (h : G.IsSRGWith 99 14 1 2) : ∃ c : Corners G, SingularPlane c := by
  obtain ⟨c⟩ := corners_exist G
  exact ⟨c,singular_plane h c⟩

end Conway99.Transport
