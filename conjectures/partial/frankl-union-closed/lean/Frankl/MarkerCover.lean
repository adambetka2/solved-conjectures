module

public import Frankl.TripleCounts

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace TripleTags


attribute [local irreducible] full broad scarce dense labels family subsetRows

theorem hits {M Y : Finset I} (hm : M ⊆ Y) (he : triples ⊆ hit M) : Y ∈ dense := by
  unfold dense
  refine mem_filter.mpr ⟨show Y ∈ allBits from mem_powerset.mpr (subset_univ Y), ?_⟩
  by_contra ht
  have hc : 3 ≤ ((univ : Finset I) \ Y).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hc
  exact (mem_filter.mp (he (mem_powersetCard.mpr ⟨subset_univ R,hc⟩))).2
    (disjoint_of_subset_right hm (subset_sdiff.mp hr).2)

theorem shape {X} (hx : X ∈ family true ⊻ family false) :
    X ∈ full ∨ ∃ p ∈ labels, ∃ Y ∈ allBits, ∃ M ⊆ Y, X = output p Y (hit M) := by
  obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp hx
  unfold family at ha hb
  obtain ⟨⟨i,S⟩,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j,M⟩,hj,rfl⟩ := mem_image.mp hb
  have hy : S ∪ M ∈ allBits := mem_powerset.mpr (subset_univ _)
  by_cases hz : i = 0
  · subst i
    left
    unfold full
    refine mem_image.mpr ⟨_,hy,?_⟩
    have hl : Twin.label 8 true 0 ∪ Twin.label 8 false j = range 8 := by
      rw [show Twin.label 8 true 0 = range 8 by simp [Twin.label]]
      exact union_eq_left.mpr (filter_subset _ _)
    have hh : triples ∪ hit M = triples := union_eq_left.mpr (filter_subset _ _)
    simp only [pack, disjSum_union, mark, ite_true, Bool.false_eq_true, ite_false, hl, hh]
  · right
    have hl : (i,j) ∈ labels := by
      unfold labels
      exact mem_product.mpr ⟨mem_erase.mpr ⟨hz,(mem_product.mp hi).1⟩,(mem_product.mp hj).1⟩
    refine ⟨(i,j),hl,_,hy,M,subset_union_right,?_⟩
    simp only [pack,mark,hz,output,disjSum_union,ite_true,ite_false,Bool.false_eq_true,empty_union]

attribute [local irreducible] allBits

theorem total : family true ⊻ family false ⊆ broad := by
  intro X hx
  unfold broad
  rcases shape hx with h|⟨p,hp,Y,hy,M,hm,rfl⟩
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
      ⟨Y,hy,mem_image.mpr ⟨M,mem_powerset.mpr hm,rfl⟩⟩⟩)

theorem marker {R} (hr : R ∈ triples) :
    Sum.inr (Sum.inr R) ∈ ground (family true) := by
  rw [← degree_pos, first_mark hr]
  decide

theorem missed {A} (ha : A ∈ subsetRows) (R : Finset I) : Sum.inr (Sum.inr R) ∉ A := by
  unfold subsetRows at ha
  obtain ⟨⟨i,Y⟩,hi,rfl⟩ := mem_image.mp ha
  have hh : i ≠ 0 := (mem_erase.mp (mem_product.mp hi).1).1
  simp [pack,mark,hh]

theorem restricted {A X} (ha : A ∈ subsetRows) (hx : X ∈ family true ⊻ family false)
    (h : ground (family true) \ A ⊆ X) : X ∈ scarce := by
  unfold scarce
  rcases shape hx with h|⟨p,hp,Y,_,M,hm,rfl⟩
  · exact mem_union_left _ h
  have hh : triples ⊆ hit M := fun R hr => inr_mem_disjSum.mp (inr_mem_disjSum.mp
    (h (mem_sdiff.mpr ⟨marker hr,missed ha R⟩)))
  have he : hit M = triples := Subset.antisymm (filter_subset _ _) hh
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image.mpr
    ⟨Y,hits hm hh,by rw [he]⟩⟩)

end TripleTags

end Frankl
