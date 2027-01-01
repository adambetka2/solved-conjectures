module

public import Conway99.CornerSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.CornerForms

open Finset Matrix Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v w a b c : V}

structure Closed (G : _root_.SimpleGraph V) (S : Finset (Site V)) : Prop where
  valid : ∀ ⦃x u v⦄, (x,u,v) ∈ S → Corner G x u v
  swap : ∀ ⦃x u v⦄, (x,u,v) ∈ S → (x,v,u) ∈ S
  turn : ∀ ⦃x u v w⦄, (x,u,v) ∈ S → G.Adj x w → G.Adj v w → (x,u,w) ∈ S
  center : ∀ ⦃x u v y⦄, (x,u,v) ∈ S → G.Adj u y → G.Adj v y → (y,u,v) ∈ S

def arms (S : Finset (Site V)) : Finset V := univ.filter fun u => ∃ x v, (x,u,v) ∈ S

def link (S : Finset (Site V)) (u : V) : Finset V := univ.filter fun v => ∃ x, (x,u,v) ∈ S

variable {S : Finset (Site V)}

@[simp] lemma mem_arms : u ∈ arms S ↔ ∃ x v, (x,u,v) ∈ S := by simp [arms]

@[simp] lemma mem_link : v ∈ link S u ↔ ∃ x, (x,u,v) ∈ S := by simp [link]

omit [DecidableRel G.Adj] in
lemma Closed.apart (p : Closed G S) (m : v ∈ link S u) : u ≠ v ∧ ¬ G.Adj u v := by
  obtain ⟨x,e⟩ := mem_link.mp m
  exact (p.valid e).2.2

lemma Closed.two_steps (p : Closed G S) (h : G.IsSRGWith 99 14 1 2) (m : v ∈ link S u) :
    ∃ a b, a ∈ link S u ∧ b ∈ link S u ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  obtain ⟨x,y,d,e⟩ := card_eq_two.mp (two h (mem_across.mpr (p.apart m)))
  obtain ⟨xu,xv⟩ := mem_common.mp (show x ∈ common G u v by rw [e]; simp)
  obtain ⟨yu,yv⟩ := mem_common.mp (show y ∈ common G u v by rw [e]; simp)
  let a := mate h x v
  let b := mate h y v
  obtain ⟨xa,va⟩ := mate_adj h xv.symm
  obtain ⟨yb,vb⟩ := mate_adj h yv.symm
  obtain ⟨z,l⟩ := mem_link.mp m
  have ma : a ∈ link S u := mem_link.mpr ⟨x,p.turn (p.center l xu xv) xa va⟩
  have mb : b ∈ link S u := mem_link.mpr ⟨y,p.turn (p.center l yu yv) yb vb⟩
  refine ⟨a,b,ma,mb,va,vb,?_,?_⟩
  · intro j
    change G.Adj y b at yb
    rw [← j] at yb
    exact d (Diagonal.unique h va xv xa.symm yv yb.symm)
  · intro j
    have q : x = b := Diagonal.unique h va xv xa.symm vb j
    exact (p.apart mb).2 (q ▸ xu)

lemma Closed.link_size (p : Closed G S) (h : G.IsSRGWith 99 14 1 2) (m : u ∈ arms S) :
    4 ≤ (link S u).card := by
  obtain ⟨x,v,l⟩ := mem_arms.mp m
  have mv := mem_link.mpr ⟨x,l⟩
  obtain ⟨a,b,ma,mb,va,vb,d,n⟩ := p.two_steps h mv
  obtain ⟨c,w,mc,mw,ac,aw,cw,_⟩ := p.two_steps h ma
  have o : ∃ t, t ∈ link S u ∧ G.Adj a t ∧ t ≠ v := by
    by_cases q : c = v
    · exact ⟨w,mw,aw,q ▸ cw.symm⟩
    exact ⟨c,mc,ac,q⟩
  obtain ⟨t,mt,at',tv⟩ := o
  have tb : t ≠ b := fun e => n (e ▸ at')
  have e : ({t,v,a,b} : Finset V) ⊆ link S u :=
    insert_subset mt (insert_subset mv (insert_subset ma (singleton_subset_iff.mpr mb)))
  have r := card_le_card e
  simpa [tv,at'.ne.symm,tb,va.ne,vb.ne,d] using r

end Conway99.CornerForms
