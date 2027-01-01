module

public import Frankl.WholeTraces

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

variable {X : Finset α}

def belowRows (U : Finset (Finset α)) (X : Finset α) :=
  U.filter fun A => A ⊆ X

def varying (U : Finset (Finset α)) (X : Finset α) :=
  (ground (belowRows U X)).filter fun x => ∃ A ∈ belowRows U X, x ∉ A

theorem overlap (hp : EqualPair F G) (hu : Layer F U) (hv : Layer G V) :
    (U ⊻ G) ∩ (F ⊻ V) = U ⊻ V := by
  refine Subset.antisymm ?_ (subset_inter (sups_subset_left hv.sub) (sups_subset_right hu.sub))
  intro X hx
  obtain ⟨hl,hr⟩ := mem_inter.mp hx
  obtain ⟨A,ha,B,hb,he⟩ := mem_sups.mp hl
  obtain ⟨D,hd,E,he',hh⟩ := mem_sups.mp hr
  refine mem_sups.mpr ⟨A ∪ D,hu.upper ha (hp.first (hu.sub ha) hd) subset_union_left,
    B ∪ E,hv.upper he' (hp.second hb (hv.sub he')) subset_union_right,?_⟩
  change (A ∪ D) ∪ (B ∪ E) = X
  change A ∪ B = X at he
  change D ∪ E = X at hh
  rw [union_union_union_comm,he,hh,union_self]

theorem Defect.touches (h : Defect F G U) (hf : SupClosed (↑F : Set (Finset α)))
    (hu : (belowRows U X).Nonempty) : Hits (belowRows G X) (varying U X) := by
  intro B hb
  obtain ⟨hb,hx⟩ := mem_filter.mp hb
  have hh : (belowRows (U ⊻ G) X).card < (belowRows U X).card :=
    h.lower hf (fun A => A ⊆ X) (fun _ _ h1 h2 => h1.trans h2) hu
  by_contra hn
  have hd {A R} (ha : A ∈ belowRows U X) (hr : R ∈ belowRows U X)
      (he : A ∪ B = R ∪ B) : A ⊆ R := by
    intro x hxa
    have hh : x ∈ R ∪ B := he ▸ mem_union_left _ hxa
    by_contra hxr
    have hxb := (mem_union.mp hh).resolve_left hxr
    exact hn ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨subset_top ha hxa,R,hr,hxr⟩,hxb⟩⟩
  apply hh.not_ge
  refine card_le_card_of_injOn (fun A => A ∪ B) ?_ ?_
  · intro A ha
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨sup_mem_sups ha hb,union_subset hs hx⟩
  · intro A ha R hr he
    exact Subset.antisymm (hd ha hr he) (hd hr ha he.symm)

def MinimalUnion (U V : Finset (Finset α)) (X : Finset α) : Prop :=
  X ∈ U ⊻ V ∧ ∀ Y ∈ U ⊻ V, Y ⊆ X → X ⊆ Y

theorem MinimalUnion.swap (h : MinimalUnion U V X) : MinimalUnion V U X := by
  unfold MinimalUnion
  rw [sups_comm]
  exact h

theorem MinimalUnion.full (h : MinimalUnion U V X) {A B}
    (ha : A ∈ belowRows U X) (hb : B ∈ belowRows V X) : A ∪ B = X := by
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨hb,hy⟩ := mem_filter.mp hb
  have hh := union_subset hx hy
  exact Subset.antisymm hh (h.2 _ (sup_mem_sups ha hb) hh)

theorem MinimalUnion.contains (h : MinimalUnion U V X) {B}
    (hb : B ∈ belowRows V X) : varying U X ⊆ B := by
  intro x hx
  obtain ⟨hg,A,ha,hn⟩ := mem_filter.mp hx
  obtain ⟨R,hr,hxr⟩ := mem_ground.mp hg
  have hxx : x ∈ X := (mem_filter.mp hr).2 hxr
  rw [← h.full ha hb] at hxx
  exact (mem_union.mp hxx).resolve_left hn

theorem MinimalUnion.separate (h : MinimalUnion U V X) :
    Disjoint (varying U X) (varying V X) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨_,B,hb,hn⟩ := mem_filter.mp hy
  exact hn (h.contains hb hx)

theorem MinimalUnion.outside (h : MinimalUnion U V X) (hp : EqualPair F G)
    (hu : U ⊆ F) {x} (hx : x ∈ varying U X) :
    (G.filter fun B => x ∉ B).card = degree F x ∧
    ∃ B ∈ G, x ∉ B ∧ B ∉ belowRows V X := by
  obtain ⟨A,ha,hxa⟩ := mem_ground.mp (mem_filter.mp hx).1
  have hg := subset_top (hu (mem_filter.mp ha).1) hxa
  have hh := hp.equal x (mem_union_left _ hg)
  have he := card_filter_add_card_filter_not (s := G) fun S => x ∈ S
  change degree G x + _ = G.card at he
  have hc : (G.filter fun B => x ∉ B).card = degree F x := by have := hp.size; omega
  obtain ⟨B,hb⟩ := card_pos.mp (hc.symm ▸ degree_pos.mpr hg : 0 < (G.filter fun B => x ∉ B).card)
  obtain ⟨hb,hn⟩ := mem_filter.mp hb
  exact ⟨hc,B,hb,hn,fun hl => hn (h.contains hl hx)⟩

theorem MinimalUnion.both (h : MinimalUnion U V X) (hp : EqualPair F G)
    (hu : Defect F G U) (hv : Defect G F V) :
    (varying U X).Nonempty ∧ (varying V X).Nonempty ∧
    Hits (belowRows G X) (varying U X) ∧ Hits (belowRows F X) (varying V X) := by
  obtain ⟨A,ha,B,hb,he⟩ := mem_sups.mp h.1
  have hA : A ⊆ X := he ▸ subset_union_left
  have hB : B ⊆ X := he ▸ subset_union_right
  have hl := hu.touches hp.first (X := X) ⟨A,mem_filter.mpr ⟨ha,hA⟩⟩
  have hr := hv.touches hp.second (X := X) ⟨B,mem_filter.mpr ⟨hb,hB⟩⟩
  obtain ⟨x,hx⟩ := hl B (mem_filter.mpr ⟨hv.sub hb,hB⟩)
  obtain ⟨y,hy⟩ := hr A (mem_filter.mpr ⟨hu.sub ha,hA⟩)
  exact ⟨⟨x,(mem_inter.mp hx).1⟩,⟨y,(mem_inter.mp hy).1⟩,hl,hr⟩

theorem common (hp : EqualPair F G) (hg : 2 * (F ⊻ G).card < F.card) :
    ∃ U V X, Defect F G U ∧ Defect G F V ∧ MinimalUnion U V X ∧
      Disjoint (varying U X) (varying V X) ∧
      (varying U X).Nonempty ∧ (varying V X).Nonempty ∧
      Hits (belowRows G X) (varying U X) ∧ Hits (belowRows F X) (varying V X) := by
  obtain ⟨⟨U,hu⟩,V,hv⟩ := simultaneous hp hg
  obtain ⟨X,hx,hm⟩ := (U ⊻ V).exists_min_image card (hu.nonempty.sups hv.nonempty)
  have he : MinimalUnion U V X :=
    ⟨hx,fun Y hy hs => (eq_of_subset_of_card_le hs (hm Y hy)).symm.subset⟩
  exact ⟨U,V,X,hu,hv,he,he.separate,he.both hp hu hv⟩

end Whole

end Frankl
