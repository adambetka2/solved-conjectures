module

public import Frankl.WholeExchange
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

theorem Cuts.matching (h : Cuts F G) : Matching F G := by
  let dummy := range (F.card / 2)
  let t (a : ↥F) := (({a.val} : Finset (Finset α)) ⊻ G).disjSum dummy
  have hall (L : Finset ↥F) : L.card ≤ (L.biUnion t).card := by
    rcases L.eq_empty_or_nonempty with hL | ⟨a,ha⟩
    · simp [hL]
    let U := L.image Subtype.val
    have hu : U ⊆ F := image_subset_iff.mpr fun x _ => x.property
    have hc : U.card = L.card := card_image_of_injective _ Subtype.val_injective
    have ht : (U ⊻ G).disjSum dummy ⊆ L.biUnion t := by
      intro z hz
      cases z with
      | inl X =>
        obtain ⟨A,hA,B,hB,rfl⟩ := mem_sups.mp (inl_mem_disjSum.mp hz)
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
        exact mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr
          (sup_mem_sups (mem_singleton_self _) hB)⟩
      | inr i => exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (inr_mem_disjSum.mp hz)⟩
    apply le_trans _ (card_le_card ht)
    rw [card_disjSum,show dummy.card = F.card / 2 from card_range _]
    have := h U hu
    omega
  obtain ⟨e,hi,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let p (x : ↥F) := (e x).isLeft = true
  let L : Finset ↥F := univ.filter p
  let R : Finset ↥F := univ.filter fun x => ¬ p x
  have hk : R.card ≤ dummy.card := by
    have hs : Set.MapsTo e ↑R ↑((∅ : Finset (Finset α)).disjSum dummy) := by
      intro x hx
      have hh := he x
      have hn := (mem_filter.mp hx).2
      cases heq : e x with
      | inl X => exact (hn (by simp [p,heq])).elim
      | inr i =>
        rw [heq] at hh
        exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp hh)
    simpa using card_le_card_of_injOn e hs hi.injOn
  have hp : L.card + R.card = F.card := by
    simpa only [card_univ,Fintype.card_coe] using
      (card_filter_add_card_filter_not (s := (univ : Finset ↥F)) p)
  let D := L.image Subtype.val
  let f (A : Finset α) := if ha : A ∈ F then (e ⟨A,ha⟩).elim id (fun _ => ∅) else ∅
  have hf (x : ↥F) (hx : x ∈ L) : e x = Sum.inl (f x.val) := by
    have h1 := (mem_filter.mp hx).2
    cases heq : e x with
    | inl X => simp [f,x.property,heq]
    | inr i => simp [p,heq] at h1
  refine ⟨D,image_subset_iff.mpr (fun x _ => x.property),?_,f,?_,?_⟩
  · rw [show D.card = L.card from card_image_of_injective _ Subtype.val_injective]
    rw [show dummy.card = F.card / 2 from card_range _] at hk
    omega
  · intro A ha B hb h1
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact congrArg Subtype.val (hi ((hf x hx).trans ((congrArg Sum.inl h1).trans (hf y hy).symm)))
  · intro A ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hh := he x
    rw [hf x hx] at hh
    obtain ⟨Y,hY,B,hB,hb⟩ := mem_sups.mp (inl_mem_disjSum.mp hh)
    rw [mem_singleton.mp hY] at hb
    exact ⟨B,hB,hb.symm⟩

theorem code_iff_cuts : Code F G ↔ Cuts F G :=
  ⟨fun h => h.matching.cuts, fun h => h.matching.code⟩

end Whole

end Frankl
