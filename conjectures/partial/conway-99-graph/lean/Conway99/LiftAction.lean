module

public import Conway99.CornerLift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {L : Face G} {i x : V}

lemma Corners.row_inside (c : Corners G) (p : i ∈ L.val) (j : Fin 2) :
    (Matrix.of (edge G) * c.directions L) i j = -c.directions L i j := by
  have t (u : V) : edge G i u * c.directions L u j =
      c.directions L u j - (if u = i then c.directions L u j else 0) := by
    by_cases q : u ∈ L.val
    · by_cases n : u = i
      · subst u
        simp [edge]
      simp [edge,side_mem p q (Ne.symm n),n]
    simp [c.directions_out q]
  have z : ∑ u, c.directions L u j = 0 := by
    simpa [constantMatrix,Matrix.mul_apply] using
      congrArg (fun Z => Z i j) (c.directions_zero L)
  simp only [Matrix.mul_apply,Matrix.of_apply,t,sum_sub_distrib,z,sum_ite_eq',
    ite_eq_left (mem_univ i),zero_sub]

lemma Corners.row_near (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (u : i ∉ L.val) (p : x ∈ L.val) (a : G.Adj i x) (j : Fin 2) :
    (Matrix.of (edge G) * c.directions L) i j = c.directions L x j := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem x (mem_univ _)]
  · simp [edge,a]
  intro y _ n
  by_cases q : y ∈ L.val
  · have d : ¬ G.Adj i y := fun b => n (lone_contact h u q p b a)
    simp [edge,d]
  simp [c.directions_out q]

lemma Corners.row_far (c : Corners G) (n : ¬contact L i) (j : Fin 2) :
    (Matrix.of (edge G) * c.directions L) i j = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun y _ => ?_
  by_cases q : y ∈ L.val
  · have d : ¬ G.Adj i y := fun b => n ⟨y,q,b⟩
    simp [edge,d]
  simp [c.directions_out q]

lemma Corners.ExteriorRows.read_outside {c : Corners G} {Z : Matrix V (Fin 2) ℤ}
    (p : c.ExteriorRows L Z) (h : G.IsSRGWith 99 14 1 2) (u : i ∉ L.val) (j : Fin 2) :
    cornerLift Z i j = (Matrix.of (edge G) * c.directions L) i j := by
  by_cases t : contact L i
  · obtain ⟨x,q,a⟩ := t
    rw [c.row_near h u q a]
    exact congrFun (p.lift_near u q a) j
  rw [c.row_far t]
  exact congrFun (cornerLift_zero (p.far u t)) j

lemma Corners.response_read (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    cornerLift (c.response s L) = Matrix.of (edge G) * c.directions L +
      (2 : ℤ) • c.directions L := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases p : i ∈ L.val
  · have t : binaryRow (c.response s L) i = binaryRow (c.directions L) i := by
      unfold binaryRow
      rw [response,c.red_axis h,axis,Matrix.map_mul,← RingHom.mapMatrix_apply,red_lift,
        RingHom.mapMatrix_apply,← Matrix.map_mul]
      funext k
      simp only [Matrix.row_apply,Matrix.map_apply,c.row_inside p,map_neg,ZMod.neg_eq_self_mod_two]
    have e := cornerLift_eq t
    rw [c.directions_fixed] at e
    rw [c.row_inside p,show cornerLift (c.response s L) i j = c.directions L i j from congrFun e j]
    ring
  rw [(c.exterior_response h s L).read_outside h p,c.directions_out p,mul_zero,add_zero]

lemma Corners.transfer_read (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    cornerLift (c.transfer s L) = Matrix.of (edge G) * c.directions L + c.directions L := by
  ext i j
  rw [Matrix.add_apply]
  by_cases p : i ∈ L.val
  · have t : binaryRow (c.transfer s L) i = 0 := by
      unfold binaryRow
      rw [c.transfer_parity h,Matrix.sub_mul,Matrix.one_mul]
      funext k
      simp only [Matrix.row_apply,Matrix.map_apply,Matrix.sub_apply,c.row_inside p,map_sub,map_neg,
        ZMod.neg_eq_self_mod_two,sub_self,Pi.zero_apply]
    rw [c.row_inside p,neg_add_cancel]
    exact congrFun (cornerLift_zero t) j
  rw [(c.exterior_transfer h s L).read_outside h p,c.directions_out p,add_zero]

theorem Corners.lift_inverse (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    cornerLift (c.response s L) - cornerLift (c.transfer s L) = c.directions L ∧
    Matrix.of (edge G) * cornerLift (c.transfer s L) = (12 : ℤ) • c.directions L := by
  rw [c.response_read h,c.transfer_read h,Matrix.mul_add,← Matrix.mul_assoc,adj_square h,
    Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,c.directions_zero,
    smul_zero,add_zero,sub_add_cancel]
  constructor <;> module

end Conway99.Transport

