module

public import Conway99.LinkVariation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def cornerLift (Z : Matrix V (Fin 2) ℤ) : Matrix V (Fin 2) ℤ :=
  Matrix.of fun i j =>
    ((binaryRow Z i j).val : ℤ) -
      2 * (binaryRow Z i 0).val * (binaryRow Z i 1).val

def Corners.Recovers (c : Corners G) : Prop :=
  ∀ (s : Finset (Face G)) (L : Face G) (x u y v : V),
    x ∈ L.val → u ∈ L.val → circuit G x u y v →
      pencil (cornerLift (c.response s L)) v y = c.form L x u ∧
      pencil (cornerLift (c.transfer s L)) v y = c.form L x u

variable {L M : Face G} {x u y v : V} {c : Corners G} {Z : Matrix V (Fin 2) ℤ}

omit [Fintype V] [DecidableEq V] in
lemma cornerLift_eq {T : Matrix V (Fin 2) ℤ} (e : binaryRow Z x = binaryRow T u) :
    (cornerLift Z).row x = (cornerLift T).row u := by
  funext k
  simp only [cornerLift,Matrix.row_apply,Matrix.of_apply,e]

omit [Fintype V] [DecidableEq V] in
lemma cornerLift_zero (e : binaryRow Z x = 0) : (cornerLift Z).row x = 0 := by
  funext k
  simp [cornerLift,e]

lemma Corners.directions_fixed (c : Corners G) (L : Face G) :
    cornerLift (c.directions L) = c.directions L := by
  obtain ⟨a,b,d⟩ := c.sides L
  ext i j
  by_cases t : i ∈ L.val
  · rw [c.points,mem_insert,mem_insert,mem_singleton] at t
    rcases t with rfl | rfl | rfl <;> fin_cases j <;>
      simp [cornerLift,binaryRow,directions,pulse,mark,a.ne,b.ne,d.ne,a.ne.symm,
        b.ne.symm,d.ne.symm,binaryCast] <;> decide
  simp [cornerLift,binaryRow,c.directions_out t]

lemma Corners.ExteriorRows.lift_near (p : c.ExteriorRows L Z)
    (u : v ∉ L.val) (q : x ∈ L.val) (e : G.Adj v x) :
    (cornerLift Z).row v = (c.directions L).row x := by
  simpa only [c.directions_fixed] using cornerLift_eq (p.near u q e)

omit [Fintype V] [DecidableEq V] in
lemma pencil_value (Z : Matrix V (Fin 2) ℤ) (i j : V) :
    pencil Z i j = Z.row i 0 * Z.row j 1 - Z.row i 1 * Z.row j 0 := by
  simp [pencil,quarter,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma Corners.ExteriorRows.recover (p : c.ExteriorRows L Z)
    (h : G.IsSRGWith 99 14 1 2) (a : x ∈ L.val) (b : u ∈ L.val)
    (q : circuit G x u y v) : pencil (cornerLift Z) v y = c.form L x u := by
  have t := q.missing h
  have d : y ∉ L.val := fun k => t (side_mem a k q.1)
  have f : v ∉ L.val := fun k => q.rot.missing h (side_mem b k q.2.1)
  rw [form,pencil_value,pencil_value,p.lift_near f a q.2.2.2.2.2,p.lift_near d b q.2.2.2.1.symm]

theorem Corners.recovers (c : Corners G) (h : G.IsSRGWith 99 14 1 2) : c.Recovers := by
  intro s L x u y v a b q
  exact ⟨(c.exterior_response h s L).recover h a b q,(c.exterior_transfer h s L).recover h a b q⟩

end Conway99.Transport

