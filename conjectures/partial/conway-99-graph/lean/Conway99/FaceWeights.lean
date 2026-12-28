module

public import Conway99.SpectralPlane

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma triangle_face (L : Face G) : G.IsNClique 3 L.val :=
  _root_.SimpleGraph.mem_cliqueFinset_iff.mp L.property

lemma corners_exist (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Nonempty (Corners G) := by
  have E (L : Face G) : ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ L.val = {x,y,z} := by
    obtain ⟨x,y,z,_,_,_,a⟩ := card_eq_three.mp (triangle_face L).card_eq
    have e := _root_.SimpleGraph.is3Clique_triple_iff.mp
      (show G.IsNClique 3 {x,y,z} by rw [← a]; exact triangle_face L)
    exact ⟨x,y,z,e.1,e.2.1,e.2.2,a⟩
  choose x y z m using E
  exact ⟨x,y,z,fun L => ⟨(m L).1,(m L).2.1,(m L).2.2.1⟩,fun L => (m L).2.2.2⟩

lemma faces_cover (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    ∑ L : Face G, singleTriangle L.val i j = edge G i j := by
  by_cases a : G.Adj i j
  · obtain ⟨z,iz,jz⟩ := Diagonal.triangle h a
    let L : Face G := ⟨{i,j,z},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
      (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨a,iz,jz⟩)⟩
    rw [sum_eq_single_of_mem L (mem_univ _) ?_]
    · simp [L,singleTriangle,a,a.ne,edge]
    intro T _ n
    apply ite_eq_right
    intro w
    obtain ⟨u,iu,ju,e⟩ := Diagonal.line_triple (triangle_face T) w.1 w.2.1 a.ne
    exact n (Subtype.ext (by rw [e,Diagonal.unique h a iu ju iz jz]))
  rw [edge,ite_eq_right a]
  exact sum_eq_zero fun T _ => (single_selection h (triangle_face T)).support a

lemma face_count (h : G.IsSRGWith 99 14 1 2) : Fintype.card (Face G) = 231 := by
  have a : ∑ L : Face G, ∑ i, loadAt (singleTriangle L.val) i = 1386 := by
    unfold loadAt
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (Face G)))]
    simp only [faces_cover h,degree h,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  rw [sum_congr rfl fun L _ => single_load (triangle_face L).card_eq,sum_const,card_univ,
    nsmul_eq_mul] at a
  omega

lemma Corners.mark_sum (c : Corners G) (L : Face G) (i : V) :
    mark L.val i = mark {c.x L} i + mark {c.y L} i + mark {c.z L} i := by
  obtain ⟨a,b,d⟩ := c.sides L
  have m (T : Finset V) : mark T i = ∑ j ∈ T, (if j = i then (1:ℤ) else 0) := by
    rw [sum_ite_eq']
    rfl
  simp only [m,c.points L,sum_insert (show c.x L ∉ ({c.y L,c.z L} : Finset V) by simp [a.ne,b.ne]),
    sum_pair d.ne,sum_singleton,add_assoc]

lemma Corners.form_apply (c : Corners G) (L : Face G) (i j : V) :
    c.form L i j = pulse (c.x L) (c.z L) i * pulse (c.y L) (c.z L) j -
      pulse (c.y L) (c.z L) i * pulse (c.x L) (c.z L) j := by
  simp [form,pencil,quarter,Matrix.mul_apply,Fin.sum_univ_two,directions,Function.swap]
  ring

lemma Corners.form_parity (c : Corners G) (L : Face G) (i j : V) :
    (c.form L i j : ZMod 2) = (singleTriangle L.val i j : ZMod 2) := by
  rw [c.form_apply]
  by_cases n : i = j
  · subst j
    rw [mul_comm,sub_self]
    simp [singleTriangle]
  have z (x : V) : mark {x} i * mark {x} j = 0 := by
    by_cases q : i = x
    · subst x
      simp [mark,Ne.symm n]
    simp [mark,q]
  have e : singleTriangle L.val i j = mark L.val i * mark L.val j := by
    by_cases q : i ∈ L.val <;> simp [singleTriangle,mark,n,q]
  rw [e,c.mark_sum,c.mark_sum]
  let X := c.x L
  let Y := c.y L
  let Z := c.z L
  have a : pulse X Z i * pulse Y Z j - pulse Y Z i * pulse X Z j -
      (mark {X} i + mark {Y} i + mark {Z} i) * (mark {X} j + mark {Y} j + mark {Z} j) =
      -2 * (mark {Y} i * mark {X} j + mark {X} i * mark {Z} j + mark {Z} i * mark {Y} j) := by
    unfold pulse
    linear_combination -(z X) - z Y - z Z
  apply sub_eq_zero.mp
  rw [← Int.cast_sub,a,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide]
  simp

lemma Corners.spin_parity (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (s : Finset (Face G)) :
    (Int.castRingHom (ZMod 2)).mapMatrix (c.spin s) =
      (Int.castRingHom (ZMod 2)).mapMatrix (Matrix.of (edge G)) := by
  ext i j
  change (c.spin s i j : ZMod 2) = (edge G i j : ZMod 2)
  rw [spin,Matrix.sum_apply,← faces_cover h,Int.cast_sum,Int.cast_sum]
  refine sum_congr rfl fun L _ => ?_
  split
  · rw [Matrix.neg_apply,Int.cast_neg,ZMod.neg_eq_self_mod_two,c.form_parity]
  exact c.form_parity L i j

end Conway99.Transport
