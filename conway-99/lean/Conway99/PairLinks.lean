module

public import Conway99.PairSites

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal

def sharedLinks (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y i : V) :=
  (pairSites G x y).filter fun u => G.Adj i u ∧ ∃ v ∈ pairSites G x y, G.Adj i v ∧ G.Adj u v

def linkParents (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y z u : V) :=
  (exterior G y x z).filter fun i => u ∈ sharedLinks G x y i

lemma link_parents_le (h : G.IsSRGWith 99 14 1 2) {u : ↥(pairSites G x y)} :
    (linkParents G x y z u).card ≤ 2 := by
  rw [← two h (mem_inter.mp u.property).2]
  apply card_le_card
  intro i r
  obtain ⟨m,n⟩ := mem_filter.mp r
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at m
  exact mem_common.mpr ⟨m.2.2,(mem_filter.mp n).2.1.symm⟩

lemma link_count (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : G.Adj x z) (d : G.Adj y z) (m : i ∈ exterior G y x z) :
    10 ≤ (sharedLinks G x y i).card := by
  have xi := side_apart h e b d m
  have yi : G.Adj y i := by
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at m
    exact m.2.2
  obtain ⟨a,ma,ia⟩ := (other_corner h e.symm d b m).exists
  have xa : G.Adj x a := by
    simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at ma
    exact ma.2.2
  have ay := (mem_across.mp (side_apart h e.symm d b ma)).1.symm
  have co : common G x i = {y,a} := by
    symm
    apply eq_of_subset_of_card_le
    · intro u n
      simp only [mem_insert,mem_singleton] at n
      rcases n with rfl|rfl
      · exact mem_common.mpr ⟨e,yi.symm⟩
      exact mem_common.mpr ⟨xa,ia⟩
    rw [two h xi,card_pair ay.symm]
  obtain ⟨j,ij,yj⟩ := triangle h yi.symm
  obtain ⟨k,ik,ak⟩ := triangle h ia
  let t : Finset V := {y,a,j,k}
  have valid (u : V) (w : G.Adj i u) (n : u ∉ t) : u ∈ pairSites G x y := by
    simp only [t,mem_insert,mem_singleton,not_or] at n
    apply mem_inter.mpr
    refine ⟨mem_across.mpr ⟨fun l => (mem_across.mp xi).2 (l.symm ▸ w.symm),?_⟩,
      mem_across.mpr ⟨Ne.symm n.1,fun l => n.2.2.1 (unique h yi.symm w l ij yj)⟩⟩
    intro l
    have q := mem_common.mpr ⟨l,w⟩
    rw [co,mem_insert,mem_singleton] at q
    exact q.elim n.1 n.2.1
  have c : G.neighborFinset i \ t ⊆ sharedLinks G x y i := by
    intro u s
    obtain ⟨s,n⟩ := mem_sdiff.mp s
    have w : G.Adj i u := by simpa using s
    obtain ⟨v,f,g⟩ := triangle h w
    have q : v ∉ t := by
      intro q
      simp only [t,mem_insert,mem_singleton] at q n
      rcases q with rfl|rfl|rfl|rfl
      · exact n (.inr (.inr (.inl (unique h f w g.symm ij yj))))
      · exact n (.inr (.inr (.inr (unique h f w g.symm ik ak))))
      · exact n (.inl (unique h f w g.symm yi.symm yj.symm))
      exact n (.inr (.inl (unique h f w g.symm ia ak.symm)))
    exact mem_filter.mpr ⟨valid u w n,w,v,valid v f q,f,g⟩
  have l : t.card ≤ 4 := by
    unfold t
    grw [card_insert_le,card_insert_le,card_insert_le,card_singleton]
  have r := (le_card_sdiff t (G.neighborFinset i)).trans (card_le_card c)
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at r
  omega

theorem pair_incidence (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (b : G.Adj x z) (d : G.Adj y z) :
    120 ≤ ∑ u : ↥(pairSites G x y), (linkParents G x y z u).card := by
  have w : ∀ i ∈ exterior G y x z, 10 ≤ (sharedLinks G x y i).card :=
    fun _ m => link_count h e b d m
  have l := sum_le_sum w
  rw [sum_const,twelve_side h e b d] at l
  change 120 ≤ _ at l
  rw [sum_coe_sort (pairSites G x y) (fun u => (linkParents G x y z u).card)]
  unfold linkParents
  simp only [card_filter]
  rw [sum_comm]
  apply l.trans_eq
  refine sum_congr rfl fun i _ => ?_
  have t : sharedLinks G x y i ⊆ pairSites G x y := filter_subset _ _
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr t]

end Conway99.Correspondence
