module

public import Frankl.WholeHall
public import Frankl.PairedTraces

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

structure Defect (F G U : Finset (Finset α)) : Prop extends Layer F U where
  gap : F.card + 2 * (U ⊻ G).card < 2 * U.card
  minimal : ∀ S ⊂ U, 2 * S.card ≤ F.card + 2 * (S ⊻ (F ⊻ G)).card

theorem layer_sups (hf : SupClosed (↑F : Set (Finset α))) (hu : Layer F U) :
    U ⊻ (F ⊻ G) = U ⊻ G := by
  have he : U ⊻ F = U := by
    refine Subset.antisymm (sups_subset_iff.mpr fun A ha B hb =>
      hu.upper ha (hf (hu.sub ha) hb) subset_union_left) ?_
    intro A ha
    exact mem_sups.mpr ⟨A,ha,A,hu.sub ha,union_self _⟩
  rw [← sups_assoc,he]

theorem raise_sups (hu : U ⊆ F) (hr : Raised F U V) : V ⊻ G ⊆ U ⊻ (F ⊻ G) := by
  classical
  let L := F.filter fun B => ∃ A ∈ U, A ⊆ B
  have hl : Layer F L := by
    refine ⟨filter_subset _ _,fun A B ha hb hab => mem_filter.mpr ⟨hb,?_⟩⟩
    obtain ⟨X,hX,hx⟩ := (mem_filter.mp ha).2
    exact ⟨X,hX,hx.trans hab⟩
  · have hh : U ⊆ L := fun A h => mem_filter.mpr ⟨hu h,A,h,Subset.rfl⟩
    have hv : V ⊆ L := by
      have hk := hr.cuts _ hl
      rw [sdiff_eq_empty_iff_subset.mpr hh,card_empty,nonpos_iff_eq_zero,
        card_eq_zero,sdiff_eq_empty_iff_subset] at hk
      exact hk
    refine sups_subset_iff.mpr fun A ha B hb => ?_
    obtain ⟨X,hX,hx⟩ := (mem_filter.mp (hv ha)).2
    refine mem_sups.mpr ⟨X,hX,_,sup_mem_sups (hr.sub ha) hb,?_⟩
    exact union_eq_right.mpr (hx.trans subset_union_left)

theorem failure_iff (hf : SupClosed (↑F : Set (Finset α))) :
    ¬ Code F (F ⊻ G) ↔ ∃ U, Defect F G U := by
  classical
  rw [code_iff_cuts]
  constructor
  · intro hn
    unfold Cuts at hn
    push Not at hn
    let L := F.powerset.filter fun S => F.card + 2 * (S ⊻ (F ⊻ G)).card < 2 * S.card
    obtain ⟨S,hs,hm⟩ := L.exists_min_image card (by
      obtain ⟨S,hs,ht⟩ := hn
      exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,ht⟩⟩)
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    obtain ⟨U,hu⟩ := raise_layer (mem_powerset.mp hs)
    refine ⟨U,hu.toLayer,?_,?_⟩
    · have := card_le_card (raise_sups (G := G) (mem_powerset.mp hs) hu)
      rw [hu.size]
      omega
    · intro T ht
      by_contra! h
      have hk := hm T (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans hu.sub),h⟩)
      exact (card_lt_card ht).not_ge (hu.size.le.trans hk)
  · rintro ⟨U,h⟩ hc
    have hh := hc _ h.sub
    rw [layer_sups hf h.toLayer] at hh
    exact h.gap.not_ge hh

end Whole

end Frankl
