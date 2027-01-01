module

public import Conway99.TriangleArea

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {L M : Face G} {x y i j : V}

lemma side_mem (p : x ∈ L.val) (q : y ∈ L.val) (n : x ≠ y) : G.Adj x y :=
  (triangle_face L).isClique p q n

lemma lone_contact (h : G.IsSRGWith 99 14 1 2) (u : i ∉ L.val)
    (p : x ∈ L.val) (q : y ∈ L.val) (a : G.Adj i x) (b : G.Adj i y) : x = y := by
  by_contra n
  obtain ⟨z,xz,yz,e⟩ := Diagonal.line_triple (triangle_face L) p q n
  apply u
  rw [e,Diagonal.unique h (side_mem p q n) a.symm b.symm xz yz]
  simp

lemma Corners.directions_out (c : Corners G) (u : i ∉ L.val) (k : Fin 2) :
    c.directions L i k = 0 := by
  rw [c.points] at u
  simp at u
  fin_cases k <;> simp [directions,pulse,mark,u]

lemma Corners.corner_separate (c : Corners G) (p : x ∈ L.val) (q : y ∈ L.val)
    (n : x ≠ y) :
    binaryRow (c.directions L) x ≠ binaryRow (c.directions L) y ∧
    binaryRow (c.directions L) x ≠ 0 := by
  have t := c.form_parity L x y
  rw [singleTriangle,ite_eq_left ⟨p,q,n⟩,Int.cast_one,c.form_apply,Int.cast_sub,Int.cast_mul,
    Int.cast_mul] at t
  change binaryRow (c.directions L) x 0 * binaryRow (c.directions L) y 1 -
    binaryRow (c.directions L) x 1 * binaryRow (c.directions L) y 0 = 1 at t
  constructor
  · intro e
    rw [e,mul_comm,sub_self] at t
    exact zero_ne_one t
  intro e
  simp [e] at t

def contact (L : Face G) (i : V) := ∃ x ∈ L.val, G.Adj i x

structure Corners.ExteriorRows (c : Corners G) (L : Face G) (Z : Matrix V (Fin 2) ℤ) : Prop where
  near : ∀ ⦃i x⦄, i ∉ L.val → x ∈ L.val → G.Adj i x →
    binaryRow Z i = binaryRow (c.directions L) x
  far : ∀ ⦃i⦄, i ∉ L.val → ¬contact L i → binaryRow Z i = 0

lemma Corners.exterior_rows (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    c.ExteriorRows L (Matrix.of (edge G) * c.directions L) := by
  constructor
  · intro i x u p a
    funext k
    unfold binaryRow
    simp only [Matrix.row_apply,Matrix.map_apply,Matrix.mul_apply,Matrix.of_apply]
    rw [sum_eq_single x]
    · simp [edge,a]
    · intro y _ n
      by_cases q : y ∈ L.val
      · have d : ¬ G.Adj i y := fun b => n (lone_contact h u q p b a)
        simp [edge,d]
      simp [c.directions_out q]
    · simp
  intro i u n
  funext k
  unfold binaryRow
  simp only [Matrix.row_apply,Matrix.map_apply,Matrix.mul_apply,Matrix.of_apply,Pi.zero_apply]
  rw [sum_eq_zero,map_zero]
  intro y _
  by_cases q : y ∈ L.val
  · have d : ¬ G.Adj i y := fun b => n ⟨y,q,b⟩
    simp [edge,d]
  simp [c.directions_out q]

lemma Corners.ExteriorRows.congr {c : Corners G} {Z T : Matrix V (Fin 2) ℤ}
    (p : c.ExteriorRows L Z) (e : ∀ i ∉ L.val, binaryRow T i = binaryRow Z i) :
    c.ExteriorRows L T :=
  ⟨fun _ _ u q a => (e _ u).trans (p.near u q a),fun _ u n => (e _ u).trans (p.far u n)⟩

lemma Corners.exterior_response (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) : c.ExteriorRows L (c.response s L) := by
  apply (c.exterior_rows h L).congr
  intro i _
  unfold binaryRow
  rw [response,c.red_axis h,axis,Matrix.map_mul,← RingHom.mapMatrix_apply,red_lift,Matrix.map_mul]
  rfl

lemma Corners.exterior_transfer (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) : c.ExteriorRows L (c.transfer s L) := by
  apply (c.exterior_rows h L).congr
  intro i u
  funext k
  unfold binaryRow
  rw [c.transfer_parity h,Matrix.sub_mul,Matrix.one_mul]
  simp only [Matrix.row_apply,Matrix.map_apply,Matrix.sub_apply,c.directions_out u,sub_zero]

end Conway99.Transport

