module

public import Frankl.BitExchange

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

def Code (F G : Finset (Finset α)) : Prop :=
  ∃ (s : Finset α → Finset α) (e : Finset α → Finset α × Bool), Exchange.Flip F s ∧
    Set.InjOn e ↑F ∧ ∀ A ∈ F, ∃ B ∈ G, (e A).1 = (if (e A).2 then s A else A) ∪ B

def Matching (F G : Finset (Finset α)) : Prop :=
  ∃ D ⊆ F, F.card ≤ 2 * D.card ∧ ∃ f : Finset α → Finset α,
    Set.InjOn f ↑D ∧ ∀ A ∈ D, ∃ B ∈ G, f A = A ∪ B

def Cuts (F G : Finset (Finset α)) : Prop :=
  ∀ U ⊆ F, 2 * U.card ≤ F.card + 2 * (U ⊻ G).card

theorem Code.matching (h : Code F G) : Matching F G := by
  obtain ⟨s,e,hs,hi,he⟩ := h
  obtain ⟨b,hb⟩ : ∃ b : Bool, F.card ≤ 2 * (F.filter fun x => (e x).2 = b).card := by
    have hh := card_filter_add_card_filter_not (s := F) (fun x => (e x).2 = true)
    simp only [Bool.not_eq_true] at hh
    by_cases h : F.card ≤ 2 * (F.filter fun x => (e x).2 = true).card
    · exact ⟨true,h⟩
    · exact ⟨false, by omega⟩
  let L := F.filter fun x => (e x).2 = b
  let p := fun x => if b then s x else x
  have hp (A) (ha : A ∈ F) : p A ∈ F ∧ p (p A) = A := by
    cases b <;> simp [p,ha,hs A ha]
  have hl : L ⊆ F := filter_subset _ _
  have hin : Set.InjOn p ↑L := by
    intro x hx y hy hxy
    exact (hp _ (hl hx)).2.symm.trans ((congrArg p hxy).trans (hp _ (hl hy)).2)
  refine ⟨L.image p,image_subset_iff.mpr (fun x hx => (hp _ (hl hx)).1),
    by rw [card_image_of_injOn hin]; exact hb,fun x => (e (p x)).1,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    simp only [(hp _ (hl ha)).2,(hp _ (hl hc)).2] at hxy
    exact congrArg p (hi (hl ha) (hl hc) (Prod.ext hxy
      ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)))
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hB,h⟩ := he a (hl ha)
    refine ⟨B,hB,?_⟩
    change (e (p (p a))).1 = _
    rw [(hp _ (hl ha)).2, h, (mem_filter.mp ha).2]

theorem Matching.cuts (h : Matching F G) : Cuts F G := by
  obtain ⟨D,hd,hc,f,hi,hf⟩ := h
  intro U hu
  have hm : Set.MapsTo f ↑(D ∩ U) ↑(U ⊻ G) := by
    intro A ha
    obtain ⟨h1,h2⟩ := mem_inter.mp ha
    obtain ⟨B,hB,he⟩ := hf _ h1
    exact mem_sups.mpr ⟨A,h2,B,hB,he.symm⟩
  have := card_le_card_of_injOn f hm (hi.mono (coe_subset.mpr inter_subset_left))
  have := card_le_card (union_subset hd hu)
  have := card_union_add_card_inter D U
  omega

end Whole

end Frankl
