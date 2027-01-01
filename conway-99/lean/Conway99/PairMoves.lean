module

public import Conway99.FiberRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal Module

lemma turn_disjoint (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i u) (f : G.Adj i v) (g : G.Adj u v)
    (a : i ∈ across G x) (b : u ∈ across G x) (d : v ∈ across G x) :
    boundary G (triangleTurn i u v) ∈ zeroColumn G x := by
  have t := turns_signs h (triangle_turn h e f g)
  refine ⟨t.2,LinearMap.mem_ker.mpr ?_⟩
  funext j
  change boundary G (triangleTurn i u v) j x = 0
  rw [t.1,commutator_apply,Matrix.sub_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply]
  have w (k : V) (q : k ≠ i) (r : k ≠ u) (s : k ≠ v) (m : V) :
      triangleTurn i u v m k = 0 := by
    simp [triangleTurn,directedTriple,q.symm,r.symm,s.symm]
  obtain ⟨a,l⟩ := mem_across.mp a
  obtain ⟨b,n⟩ := mem_across.mp b
  obtain ⟨d,o⟩ := mem_across.mp d
  rw [sum_eq_zero (fun k _ => w x a b d k),zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro k m
  have y : G.Adj x k := by simpa using m
  exact w k (fun p => l (p ▸ y)) (fun p => n (p ▸ y)) (fun p => o (p ▸ y)) _

noncomputable def pairLabel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (u : ↥(pairSites G x y)) := (pairMoves G x y).mkQ (Pi.single u 1)

lemma pair_label_eq (h : G.IsSRGWith 99 14 1 2) {s t : ↥(pairSites G x y)}
    (yi : G.Adj y i) (xi : i ∈ across G x)
    (a : G.Adj i s) (b : G.Adj i t) (f : G.Adj s t) :
    pairLabel G x y s = pairLabel G x y t := by
  obtain ⟨sx,sy⟩ := mem_inter.mp s.property
  obtain ⟨tx,ty⟩ := mem_inter.mp t.property
  apply sub_eq_zero.mp
  rw [pairLabel,pairLabel,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨boundary G (triangleTurn i s t),⟨turn_disjoint h a b f xi sx tx,
    ⟨_,triangle_turn h a b f,rfl⟩⟩,?_⟩
  funext j
  change boundary G (triangleTurn i s t) j y = _
  rw [rotate_column h a b f yi sy ty]
  simp only [Pi.sub_apply,Pi.single_apply,Subtype.val_inj]

lemma link_partner (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : G.Adj x z) (d : G.Adj y z) {s : ↥(pairSites G x y)}
    (m : i ∈ linkParents G x y z s) :
    ∃ t : ↥(pairSites G x y), G.Adj i s ∧ G.Adj i t ∧ G.Adj s t ∧
      pairLabel G x y s = pairLabel G x y t := by
  obtain ⟨l,r⟩ := mem_filter.mp m
  have xi := side_apart h e b d l
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at l
  obtain ⟨_,a,v,p,u,w⟩ := mem_filter.mp r
  exact ⟨⟨v,p⟩,a,u,w,pair_label_eq h l.2.2 xi a u w⟩

lemma link_partners (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : G.Adj x z) (d : G.Adj y z) {s : ↥(pairSites G x y)}
    (m : 1 < (linkParents G x y z s).card) :
    ∃ t w : ↥(pairSites G x y), G.Adj s t ∧ G.Adj s w ∧ t ≠ w ∧ ¬G.Adj t w ∧
      pairLabel G x y s = pairLabel G x y t ∧ pairLabel G x y s = pairLabel G x y w := by
  obtain ⟨i,r,j,l,n⟩ := one_lt_card.mp m
  obtain ⟨t,a,f,g,p⟩ := link_partner h e b d r
  obtain ⟨w,o,u,k,q⟩ := link_partner h e b d l
  refine ⟨t,w,g,k,?_,?_,p,q⟩
  · intro y
    subst w
    exact n (unique h g a.symm f.symm o.symm u.symm)
  intro htw
  have v := unique h g a.symm f.symm k htw
  obtain ⟨l,_⟩ := mem_filter.mp r
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at l
  exact (mem_across.mp (mem_inter.mp w.property).2).2 (v ▸ l.2.2)

theorem pair_move_rank (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    45 ≤ finrank ℚ (pairMoves G x y) := by
  obtain ⟨z,b,d⟩ := triangle h e
  let D := fun u : ↥(pairSites G x y) => (linkParents G x y z u).card
  have two (u) : D u ≤ 2 := link_parents_le h
  have lower : 120 ≤ ∑ u, D u := pair_incidence h e b d
  suffices t : 3 * ∑ u, D u ≤ 8 * finrank ℚ (pairMoves G x y) by omega
  apply capacity_rank _ D two
  intro s n c
  change ∀ i ∈ s, ∀ j, pairLabel G x y i = pairLabel G x y j → j ∈ s at c
  constructor
  · intro i p
    have r := two i
    by_cases v : 1 < D i
    · obtain ⟨u,w,a,f,q,_,l,t⟩ := link_partners h e b d v
      have iu : i ≠ u := fun g => a.ne (congrArg Subtype.val g)
      have iw : i ≠ w := fun g => f.ne (congrArg Subtype.val g)
      have y' : ({i,u,w} : Finset _) ⊆ s := by
        intro j y'
        simp only [mem_insert,mem_singleton] at y'
        rcases y' with rfl|rfl|rfl
        · exact p
        · exact c _ p _ l
        exact c _ p _ t
      have z' := card_le_card y'
      simp only [card_insert_of_notMem (show i ∉ ({u,w} : Finset _) by simp [iu,iw]),card_pair q] at z'
      omega
    by_cases a : 0 < D i
    · obtain ⟨k,g⟩ := card_pos.mp a
      obtain ⟨u,_,_,iu,l⟩ := link_partner h e b d g
      have j : 1 < s.card := one_lt_card.mpr
        ⟨i,p,u,c i p u l,fun r => iu.ne (congrArg Subtype.val r)⟩
      omega
    have t := card_pos.mpr n
    omega
  intro full
  obtain ⟨i,m⟩ := n
  obtain ⟨j,k,a,f,r,q,l,t⟩ := link_partners (s := i) h e b d (by change 1 < D i; rw [full i m]; decide)
  have sj := c i m j l
  have sk := c i m k t
  have ij : i ≠ j := fun w => a.ne (congrArg Subtype.val w)
  have ik : i ≠ k := fun w => f.ne (congrArg Subtype.val w)
  have aux (v : ↥(pairSites G x y)) (u : i ≠ v) (g : G.Adj j v)
      (w : pairLabel G x y j = pairLabel G x y v) : 4 ≤ s.card := by
    have jv : j ≠ v := fun l => g.ne (congrArg Subtype.val l)
    have kv : k ≠ v := fun l => q (l.symm ▸ g)
    have a' : ({i,j,k,v} : Finset _) ⊆ s := by
      have sv := c j sj v w
      intro i' y'
      simp only [mem_insert,mem_singleton] at y'
      rcases y' with rfl|rfl|rfl|rfl <;> assumption
    have w' := card_le_card a'
    simpa [ij,ik,r,u,jv,kv] using w'
  obtain ⟨u,v,o,g,w,_,j1,j2⟩ :=
    link_partners (s := j) h e b d (by change 1 < D j; rw [full j sj]; decide)
  by_cases n' : i = u
  · exact aux v (n' ▸ w) g j2
  exact aux u n' o j1

end Conway99.Correspondence
