module

public import Conway99.PlaneImage

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {T : Type*} [Fintype T]

lemma extra_direction (h : G.IsSRGWith 99 14 1 2) {x y z : V}
    (a : G.Adj x y) (b : G.Adj x z) (d : G.Adj y z) :
    ∃ i, G.Adj i x ∧ ¬ G.Adj i y ∧ ¬ G.Adj i z ∧ i ≠ x ∧ i ≠ y ∧ i ≠ z := by
  have t : 2 < (G.neighborFinset x).card := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
    decide
  have e : ¬ G.neighborFinset x ⊆ {y,z} := fun q =>
    t.not_ge ((card_le_card q).trans (card_pair d.ne).le)
  obtain ⟨i,m,p⟩ := not_subset.mp e
  have u : G.Adj x i := by simpa using m
  rw [mem_insert,mem_singleton] at p
  have v := not_or.mp p
  exact ⟨i,u.symm,fun f => v.2 (Diagonal.unique h a u f.symm b d),
    fun f => v.1 (Diagonal.unique h b u f.symm a d.symm),u.ne.symm,v.1,v.2⟩

omit [Fintype T] in
lemma apply_pulse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i x z : V) :
    ∑ k, (Matrix.of (edge G) - (1 : Matrix V V ℤ)) i k * pulse x z k =
    edge G i x - edge G i z - pulse x z i := by
  rw [sum_congr rfl fun k _ => mul_comm _ (pulse x z k),pulse_sum]
  simp only [Matrix.sub_apply,Matrix.of_apply,Matrix.one_apply,pulse,mark,mem_singleton]
  ring

lemma Corners.transfer_minor (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    ∃ F : Fin 2 → V, Odd (((c.transfer s L).submatrix F id).det) := by
  obtain ⟨a,b,d⟩ := c.sides L
  obtain ⟨i,ix,iy,iz,mi,ni,qi⟩ := extra_direction h a b d
  obtain ⟨j,jy,jx,jz,nj,mj,qj⟩ := extra_direction h a.symm d b
  let F : Fin 2 → V := ![i,j]
  have z : (((Matrix.of (edge G) - 1) * c.directions L).submatrix F id) = 1 := by
    ext x y
    rw [Matrix.submatrix_apply,Matrix.mul_apply]
    fin_cases x <;> fin_cases y <;>
      simp only [directions,Matrix.of_apply,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,F,
        apply_pulse,Fin.zero_eta,Fin.mk_one] <;>
      simp [edge,ix,iy,iz,jx,jy,jz,pulse,mark,mi,ni,qi,mj,nj,qj]
  have e : binaryCast.mapMatrix ((c.transfer s L).submatrix F id) = 1 := by
    have m := congrArg (fun M => M.submatrix F id) (c.transfer_parity h s L)
    change binaryCast.mapMatrix ((c.transfer s L).submatrix F id) =
      binaryCast.mapMatrix (((Matrix.of (edge G) - 1) * c.directions L).submatrix F id) at m
    rwa [z,map_one] at m
  exact ⟨F,odd_cast (by rw [binaryCast.map_det,e,det_one])⟩

lemma Corners.transfer_independent (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) {R : Matrix (Fin 2) T ℤ}
    (e : c.transfer s L * R = 0) : R = 0 := by
  obtain ⟨F,u⟩ := c.transfer_minor h s L
  let M := (c.transfer s L).submatrix F id
  have r : M * R = 0 := by
    ext i j
    exact congrArg (fun Z => Z (F i) j) e
  have a := congrArg (fun Z => M.adjugate * Z) r
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_zero] at a
  exact (smul_eq_zero.mp a).resolve_left (odd_nonzero u)

theorem Corners.crossing_independent (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) {R : Matrix (Fin 2) T ℤ}
    (e : c.crossing s L * c.response s L * R = 0) : R = 0 := by
  have q := congrArg (fun M => M * R) (c.hinge_action h s L)
  simp only [Matrix.smul_mul,e,smul_zero] at q
  exact c.transfer_independent h s L ((smul_eq_zero.mp q.symm).resolve_left
    (odd_nonzero (c.odd_pivot h s L)))

end Conway99.Transport
