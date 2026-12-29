module

public import Frankl.Boundary
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {P J S : Finset (Finset α)} {f : Finset α → Finset α}

structure Relocation (P J : Finset (Finset α)) (f : Finset α → Finset α) : Prop where
  inj : Set.InjOn f (↑(P \ J) : Set (Finset α))
  onto : (P \ J).image f = J \ P
  up : ∀ A ∈ P \ J, A ⊆ f A

def crosses (P J : Finset (Finset α)) (f : Finset α → Finset α) (y : α) :=
  (P \ J).filter fun A => y ∉ A ∧ y ∈ f A

theorem Raised.balance (h : Raised F P J) (hs : Layer F S) :
    ((P \ J) ∩ S).card ≤ ((J \ P) ∩ S).card := by
  have ha : (P ∩ S) \ J = (P \ J) ∩ S := by ext; simp; tauto
  have hb : (J ∩ S) \ P = (J \ P) ∩ S := by ext; simp; tauto
  have hh : P ∩ S ∩ J = J ∩ S ∩ P := by ext; simp; tauto
  have := h.cuts S hs
  have := h.size
  have := card_sdiff_add_card_inter J S
  have := card_sdiff_add_card_inter P S
  have hp := card_sdiff_add_card_inter (P ∩ S) J
  have hj := card_sdiff_add_card_inter (J ∩ S) P
  rw [ha, hh] at hp
  rw [hb] at hj
  omega

theorem Raised.matching (h : Raised F P J) (hp : P ⊆ F) : ∃ f, Relocation P J f := by
  classical
  let t (a : ↥(P \ J)) := (J \ P).filter fun B => (a : Finset α) ⊆ B
  have hall : ∀ T : Finset ↥(P \ J), T.card ≤ (T.biUnion t).card := by
    intro T
    let S := F.filter fun B => ∃ a ∈ T, (a : Finset α) ⊆ B
    have hs : Layer F S := by
      refine ⟨filter_subset _ _, ?_⟩
      intro A B ha hb hab
      obtain ⟨a, haT, haA⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨hb, a, haT, haA.trans hab⟩
    have hl : T.image Subtype.val ⊆ (P \ J) ∩ S := by
      intro A ha
      obtain ⟨a, haT, rfl⟩ := mem_image.mp ha
      exact mem_inter.mpr ⟨a.property, mem_filter.mpr
        ⟨hp (mem_sdiff.mp a.property).1, a, haT, Subset.rfl⟩⟩
    have hr : (J \ P) ∩ S ⊆ T.biUnion t := by
      intro B hb
      obtain ⟨hb, hbS⟩ := mem_inter.mp hb
      obtain ⟨a, haT, haB⟩ := (mem_filter.mp hbS).2
      exact mem_biUnion.mpr ⟨a, haT, mem_filter.mpr ⟨hb, haB⟩⟩
    rw [← card_image_of_injective T Subtype.val_injective]
    exact (card_le_card hl).trans ((h.balance hs).trans (card_le_card hr))
  obtain ⟨g, hg, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let f := fun A => if ha : A ∈ P \ J then g ⟨A, ha⟩ else A
  have he : ∀ A (ha : A ∈ P \ J), f A = g ⟨A, ha⟩ := fun A ha => by simp only [f, ha, dite_true]
  have hf : Set.InjOn f (↑(P \ J) : Set (Finset α)) := by
    intro A ha B hb hEq
    rw [he A ha, he B hb] at hEq
    exact congrArg Subtype.val (hg hEq)
  refine ⟨f, hf, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro B hb
      obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
      rw [he A ha]
      exact (mem_filter.mp (ht ⟨A, ha⟩)).1
    rw [card_image_of_injOn hf, card_sdiff_comm h.size]
  · intro A ha
    rw [he A ha]
    exact (mem_filter.mp (ht ⟨A, ha⟩)).2

theorem Relocation.gain (h : Relocation P J f) (y : α) :
    degree P y + (crosses P J f y).card = degree J y := by
  have ha := degree_partition (show P ∩ J ⊆ P from inter_subset_left) y
  have hb := degree_partition (show J ∩ P ⊆ J from inter_subset_left) y
  rw [sdiff_inter_self_left] at ha
  rw [sdiff_inter_self_left, inter_comm] at hb
  have he : degree (J \ P) y = degree (P \ J) y + (crosses P J f y).card := by
    rw [← h.onto]
    unfold degree
    rw [filter_image, card_image_of_injOn (h.inj.mono (filter_subset _ _))]
    have hh := card_filter_add_card_filter_not (s := (P \ J).filter (fun A => y ∈ f A))
      (fun A => y ∈ A)
    have hu : ((P \ J).filter (fun A => y ∈ f A)).filter (fun A => y ∈ A) =
        (P \ J).filter (fun A => y ∈ A) := by
      ext A
      simp only [mem_filter]
      exact ⟨fun hA => ⟨hA.1.1, hA.2⟩, fun hA => ⟨⟨hA.1, h.up A hA.1 hA.2⟩, hA.2⟩⟩
    have hv : ((P \ J).filter (fun A => y ∈ f A)).filter (fun A => y ∉ A) = crosses P J f y := by
      ext A
      simp only [mem_filter, crosses]
      tauto
    rw [hu, hv] at hh
    exact hh.symm
  omega

end Frankl
