module

public import Conway99.CommutingSquares
public import Conway99.ContactBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


open Conway99.Ternary.Star (common_bound)

local notation "N" => G.neighborFinset

def siteRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x p q : V) :=
  far G x p \ G.neighborFinset q

lemma commuting_site_self (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x p : V) :
    siteRemainder G x p p = far G x p := by
  exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun i m n =>
    (mem_across.mp (mem_far.mp m).2.1).2 ((G.mem_neighborFinset _ _).mp n))

lemma commuting_site_witness (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (n : q ∈ across G x) (t : a ∈ tips G x p) (e : a ≠ b) :
    ∃ i ∈ siteRemainder G x p q, G.Adj a i ∧ ¬G.Adj b i := by
  have xa := (mem_tips.mp t).1
  obtain ⟨u,v,_,d⟩ := card_eq_two.mp (two h m)
  have f : a ∉ common G x p := disjoint_right.mp (common_tips h m) t
  rw [d,mem_insert,mem_singleton,not_or] at f
  have aq : a ≠ q := fun z => (mem_across.mp n).2 (z ▸ xa)
  let S := insert x (common G a x ∪ common G a p ∪ common G a u ∪
    common G a v ∪ common G a q ∪ common G a b)
  have c : S.card < (N a).card := by
    rw [G.card_neighborFinset_eq_degree,h.regular a]
    unfold S
    apply lt_of_le_of_lt (card_insert_le _ _)
    have l := common_bound h e
    have r := common_bound h aq
    have s := common_bound h f.1
    have y := common_bound h f.2
    have z := common_bound h (show a ≠ p from fun w => (mem_across.mp m).2 (w ▸ xa))
    have w := one h xa.symm
    grw [card_union_le,card_union_le,card_union_le,card_union_le,card_union_le]
    omega
  obtain ⟨i,l,r⟩ := exists_mem_notMem_of_card_lt_card c
  have ai := (G.mem_neighborFinset _ _).mp l
  simp only [S,mem_insert,mem_union,mem_common,ai,true_and,not_or] at r
  obtain ⟨ix,⟨⟨⟨⟨nx,np⟩,nu⟩,nv⟩,nq⟩,nb⟩ := r
  refine ⟨i,mem_sdiff.mpr ⟨mem_far.mpr ⟨mem_across.mpr ⟨Ne.symm ix,nx⟩,
    mem_across.mpr ⟨?_,np⟩,?_⟩,fun w => nq ((G.mem_neighborFinset _ _).mp w)⟩,ai,nb⟩
  · rintro rfl
    exact tip_private h m t ai.symm
  intro j hj l
  rw [d,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact nu l.symm
  exact nv l.symm

lemma commuting_site_outside (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (a b q : V) : ∃ i ∈ siteRemainder G x p q, ¬G.Adj a i ∧ ¬G.Adj b i := by
  have d (j : V) : (N j).card = 14 := by rw [G.card_neighborFinset_eq_degree,h.regular j]
  have c : (N q ∪ N a ∪ N b).card < (far G x p).card := by
    grw [card_union_le,card_union_le,d,d,d,far_size h m]
    decide
  obtain ⟨i,l,r⟩ := exists_mem_notMem_of_card_lt_card c
  simp only [mem_union,_root_.SimpleGraph.mem_neighborFinset,not_or] at r
  exact ⟨i,mem_sdiff.mpr ⟨l,fun w => r.1.1 ((G.mem_neighborFinset _ _).mp w)⟩,r.1.2,r.2⟩

lemma commuting_shared (h : G.IsSRGWith 99 14 1 2) (m : p ∈ across G x)
    (n : q ∈ across G x) (e : G.Adj p q) (xa : G.Adj x a) (pa : G.Adj p a) (qa : G.Adj q a) :
    (siteRemainder G x p q).card ≤ 41 := by
  obtain ⟨b,hb,ab⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < (common G x p).card by rw [card_singleton,two h m]; decide)
  have d := two_eq h (mem_across.mp m).1 (Ne.symm (show b ≠ a by simpa using ab))
    xa pa (mem_common.mp hb).1 (mem_common.mp hb).2
  have qb : q ≠ b := fun u => (mem_across.mp n).2 (u.symm ▸ (mem_common.mp hb).1)
  have t : N q \ far G x p ⊆ common G x q ∪ common G q b := by
    intro i r
    obtain ⟨qi,f⟩ := mem_sdiff.mp r
    have g := (G.mem_neighborFinset _ _).mp qi
    by_contra z
    rw [mem_union,not_or] at z
    apply f
    refine mem_far.mpr ⟨mem_across.mpr ⟨?_,fun u => z.1 (mem_common.mpr ⟨u,g⟩)⟩,
      mem_across.mpr ⟨?_,?_⟩,?_⟩
    · rintro rfl; exact (mem_across.mp n).2 g.symm
    · rintro rfl; exact z.2 (mem_common.mpr ⟨g,(mem_common.mp hb).2.symm⟩)
    · intro u
      have l := unique h e u g pa qa
      exact z.1 (mem_common.mpr ⟨l.symm ▸ xa,g⟩)
    intro j hj l
    rw [d,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · have w := unique h qa g l.symm e.symm pa.symm
      exact z.2 (mem_common.mpr ⟨g,w.symm ▸ (mem_common.mp hb).2.symm⟩)
    exact z.2 (mem_common.mpr ⟨g,l.symm⟩)
  have a₁ := (card_le_card t).trans (card_union_le _ _)
  rw [two h n] at a₁
  have a₂ := common_bound h qb
  have b₁ := card_sdiff_add_card_inter (N q) (far G x p)
  have b₂ := card_sdiff_add_card_inter (far G x p) (N q)
  rw [G.card_neighborFinset_eq_degree,h.regular q,inter_comm] at b₁
  rw [far_size h m] at b₂
  unfold siteRemainder
  omega

end Conway99.Correspondence
