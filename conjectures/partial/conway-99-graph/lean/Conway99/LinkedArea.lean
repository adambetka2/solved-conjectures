module

public import Conway99.SquareContact

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {L M : Face G} {i j : V} {c : Corners G} {Z : Matrix V (Fin 2) ℤ}

lemma linked.touches (e : linked L M) (u : i ∈ M.val) (v : j ∈ M.val)
    (n : i ≠ j) : contact L i ∨ contact L j := by
  obtain ⟨_,x,xL,y,yL,p,pM,q,qM,_,_,_,a,b,d⟩ := e
  have cp : contact L p := ⟨y,yL,a.symm⟩
  have cq : contact L q := ⟨x,xL,d⟩
  obtain ⟨k,_,_,f⟩ := Diagonal.line_triple (triangle_face M) u v n
  by_contra! r
  have eq (z : V) (w : z ∈ M.val) (s : contact L z) : z = k := by
    rw [f,mem_insert,mem_insert,mem_singleton] at w
    exact (w.resolve_left (fun g => r.1 (g ▸ s))).resolve_left (fun g => r.2 (g ▸ s))
  exact b.ne ((eq _ pM cp).trans (eq _ qM cq).symm)

lemma Corners.ExteriorRows.separate (p : c.ExteriorRows L Z)
    (h : G.IsSRGWith 99 14 1 2) (d : Disjoint L.val M.val)
    (u : i ∈ M.val) (v : j ∈ M.val) (n : i ≠ j) (r : contact L i) :
    binaryRow Z i ≠ binaryRow Z j := by
  have a : ∀ t ∈ M.val, t ∉ L.val := fun _ w k => disjoint_left.mp d k w
  obtain ⟨x,xL,ix⟩ := r
  rw [p.near (a i u) xL ix]
  by_cases t : contact L j
  · obtain ⟨y,yL,jy⟩ := t
    have k : x ≠ y := by
      rintro rfl
      exact n (lone_contact h (fun m => disjoint_left.mp d xL m) u v ix.symm jy.symm)
    rw [p.near (a j v) yL jy]
    exact (c.corner_separate xL yL k).1
  rw [p.far (a j v) t]
  obtain ⟨y,q,_,_,n',_,_⟩ := two_others xL
  exact (c.corner_separate xL q n'.symm).2

lemma Corners.ExteriorRows.area_link (p : c.ExteriorRows L Z)
    (h : G.IsSRGWith 99 14 1 2) (n : L ≠ M) : Odd (c.area M Z) ↔ linked L M := by
  rw [c.area_rows]
  refine ⟨p.link_of_injective h n,fun e i u j v q => ?_⟩
  by_contra k
  rcases e.touches u v k with r | t
  · exact p.separate h e.1 u v k r q
  exact p.separate h e.1 v u (Ne.symm k) t q.symm

lemma Corners.block_scale (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (M L : Face G) :
    c.block s M L = (77 : ℤ) • ((c.directions M)ᵀ * c.response s L) := by
  rw [block,axis,transpose_mul,lift_transpose,Matrix.mul_assoc,c.response_lift h,Matrix.mul_smul]

lemma Corners.coupling_area (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L M : Face G) :
    c.coupling s L M = 77^2 * c.area M (c.response s L) := by
  rw [coupling,c.block_scale h,Matrix.det_smul,Fintype.card_fin,area]

theorem Corners.detects (c : Corners G) (h : G.IsSRGWith 99 14 1 2) : c.Detects := by
  intro s L M n
  have e := (c.exterior_response h s L).area_link h n
  refine ⟨e,(c.exterior_transfer h s L).area_link h n,?_⟩
  rw [c.coupling_area h,Int.odd_mul,show Odd ((77 : ℤ)^2) ↔ True from iff_true_intro (by decide),true_and,e]

end Conway99.Transport

