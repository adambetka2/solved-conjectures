module

public import Frankl.MinimalTight

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T D E : Finset (Finset α)} {C : Finset α}

structure EqualSections (F G U : Finset (Finset α)) : Prop where
  cover : G ∪ U = F
  disjoint : Disjoint G U
  equal : G.card = U.card
  base : SupClosed (↑G : Set (Finset α))
  upper : SupClosed (↑U : Set (Finset α))
  absorb : ∀ A ∈ U, ∀ B ∈ G, A ∪ B ∈ U

theorem EqualSections.split (h : SupClosed (↑F : Set (Finset α))) (he : 2 * degree F x = F.card) :
    EqualSections F (F.filter fun A => x ∉ A) (F.filter fun A => x ∈ A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext A
    simp only [mem_union, mem_filter]
    tauto
  · exact disjoint_left.mpr fun _ hl hu => (mem_filter.mp hl).2 (mem_filter.mp hu).2
  · unfold degree at he
    have := card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    omega
  · intro A ha B hb
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    obtain ⟨hb, hy⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨h ha hb, fun hu => (mem_union.mp hu).elim hx hy⟩
  · intro A ha B hb
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h ha (mem_filter.mp hb).1, mem_union_left _ hx⟩
  · intro A ha B hb
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h ha (mem_filter.mp hb).1, mem_union_left _ hx⟩

namespace EqualSections

variable (s : EqualSections F G U)
include s

theorem total : G.card + U.card = F.card := s.cover ▸ (card_union_of_disjoint s.disjoint).symm

theorem small (hn : F.Nonempty) : G.card < F.card ∧ U.card < F.card := by
  have := s.total
  have := s.equal
  have := card_pos.mpr hn
  omega

theorem used (hn : F.Nonempty) : G.Nonempty ∧ U.Nonempty := by
  have := s.total
  have := s.equal
  have := card_pos.mpr hn
  exact ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩

theorem counts (i : α) : degree G i + degree U i = degree F i := by
  have hd : Disjoint (G.filter fun A => i ∈ A) (U.filter fun A => i ∈ A) :=
    s.disjoint.mono (filter_subset _ _) (filter_subset _ _)
  rw [← s.cover, degree, degree, degree, filter_union, card_union_of_disjoint hd]

theorem left : G ⊆ F := s.cover ▸ subset_union_left

theorem right : U ⊆ F := s.cover ▸ subset_union_right

theorem translate (ha : A ∈ U) (hd : Disjoint A (ground G)) :
    G.image (fun B => A ∪ B) = U ∧ Set.InjOn (fun B => A ∪ B) (↑G : Set (Finset α)) := by
  have hi : Set.InjOn (fun B => A ∪ B) (↑G : Set (Finset α)) := by
    intro L hl M hm he
    have hx : ∀ B ∈ G, (A ∪ B) \ A = B := by
      intro B hb
      ext y
      simp only [mem_sdiff, mem_union]
      have ht : y ∈ B → y ∉ A := fun h k => disjoint_left.mp hd k (mem_subset_ground hb h)
      tauto
    exact (hx L hl).symm.trans ((congrArg (fun X => X \ A) he).trans (hx M hm))
  exact ⟨eq_of_subset_of_card_le (image_subset_iff.mpr (s.absorb _ ha))
    ((card_image_of_injOn hi).symm ▸ s.equal.ge), hi⟩

theorem translate_degree (ha : A ∈ U) (hd : Disjoint A (ground G)) (i : α) :
    degree U i = if i ∈ A then G.card else degree G i := by
  obtain ⟨he, hi⟩ := s.translate ha hd
  rw [← he, degree, filter_image, card_image_of_injOn (hi.mono (filter_subset _ _))]
  by_cases hx : i ∈ A <;> simp [hx, degree]

end EqualSections

end Frankl
