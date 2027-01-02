module

public import Conway99.ExteriorRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {L M : Face G} {x y i j : V} {c : Corners G} {Z : Matrix V (Fin 2) ℤ}

lemma same_face (h : G.IsSRGWith 99 14 1 2)
    (p : x ∈ L.val) (q : y ∈ L.val) (r : x ∈ M.val) (t : y ∈ M.val) (n : x ≠ y) : L = M := by
  obtain ⟨z,xz,yz,e⟩ := Diagonal.line_triple (triangle_face L) p q n
  obtain ⟨w,xw,yw,f⟩ := Diagonal.line_triple (triangle_face M) r t n
  exact Subtype.ext (by rw [e,f,Diagonal.unique h (side_mem p q n) xz yz xw yw])

lemma two_others (p : x ∈ L.val) :
    ∃ i ∈ L.val, ∃ j ∈ L.val, i ≠ x ∧ j ≠ x ∧ i ≠ j := by
  have t : (L.val.erase x).card = 2 := by rw [card_erase_of_mem p,(triangle_face L).card_eq]
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp t
  have u := mem_erase.mp (show i ∈ L.val.erase x by simp [e])
  have v := mem_erase.mp (show j ∈ L.val.erase x by simp [e])
  exact ⟨i,u.2,j,v.2,u.1,v.1,n⟩

lemma Corners.ExteriorRows.apart (p : c.ExteriorRows L Z) (h : G.IsSRGWith 99 14 1 2)
    (n : L ≠ M) (f : Set.InjOn (binaryRow Z) M.val) : Disjoint L.val M.val := by
  rw [disjoint_left]
  intro x r s
  obtain ⟨i,u,j,v,a,b,d⟩ := two_others s
  have e : i ∉ L.val := fun k => n (same_face h k r u s a)
  have g : j ∉ L.val := fun k => n (same_face h k r v s b)
  exact d (f u v ((p.near e r (side_mem u s a)).trans (p.near g r (side_mem v s b)).symm))

lemma Corners.ExteriorRows.one_contact (p : c.ExteriorRows L Z)
    (d : Disjoint L.val M.val) (f : Set.InjOn (binaryRow Z) M.val) (u : i ∈ M.val)
    (v : j ∈ M.val) (n : i ≠ j) : contact L i ∨ contact L j := by
  by_contra! e
  have a : ∀ k ∈ M.val, k ∉ L.val := fun _ w r => disjoint_left.mp d r w
  exact n (f u v ((p.far (a i u) e.1).trans (p.far (a j v) e.2).symm))

lemma Corners.ExteriorRows.two_contacts (p : c.ExteriorRows L Z)
    (d : Disjoint L.val M.val) (f : Set.InjOn (binaryRow Z) M.val) :
    ∃ u ∈ M.val, ∃ v ∈ M.val, u ≠ v ∧ contact L u ∧ contact L v := by
  obtain ⟨x,r⟩ := card_pos.mp (show 0 < M.val.card by rw [(triangle_face M).card_eq]; decide)
  obtain ⟨i,u,j,v,_,_,n⟩ := two_others r
  have k : ∃ t ∈ M.val, contact L t :=
    (p.one_contact d f u v n).elim (fun e => ⟨_,u,e⟩) (fun e => ⟨_,v,e⟩)
  obtain ⟨t,tM,e⟩ := k
  obtain ⟨a,w,b,l,at',bt,m⟩ := two_others tM
  exact (p.one_contact d f w l m).elim (fun q => ⟨t,tM,a,w,at'.symm,e,q⟩)
    (fun q => ⟨t,tM,b,l,bt.symm,e,q⟩)

lemma contacts_link (h : G.IsSRGWith 99 14 1 2) (d : Disjoint L.val M.val)
    (u : i ∈ M.val) (v : j ∈ M.val) (n : i ≠ j) (r : contact L i) (t : contact L j) :
    linked L M := by
  obtain ⟨x,xL,ix⟩ := r
  obtain ⟨y,yL,jy⟩ := t
  have a : x ∉ M.val := fun m => disjoint_left.mp d xL m
  have k : x ≠ y := by
    rintro rfl
    exact n (lone_contact h a u v ix.symm jy.symm)
  exact ⟨d,x,xL,y,yL,j,v,i,u,fun e => a (e.symm ▸ v),
    fun e => disjoint_left.mp d yL (e.symm ▸ u),side_mem xL yL k,jy.symm,side_mem v u n.symm,ix⟩

lemma Corners.ExteriorRows.link_of_injective (p : c.ExteriorRows L Z)
    (h : G.IsSRGWith 99 14 1 2) (n : L ≠ M) (f : Set.InjOn (binaryRow Z) M.val) :
    linked L M := by
  have d := p.apart h n f
  obtain ⟨i,u,j,v,q,r,t⟩ := p.two_contacts d f
  exact contacts_link h d u v q r t

end Conway99.Transport

