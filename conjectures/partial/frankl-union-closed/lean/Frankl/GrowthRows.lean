module

public import Frankl.SectionSigns

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def ForcesGrowth (G U : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ R ∈ U, ∃ B ∈ G, A ⊂ B ∧ B ⊆ A ∪ R

open scoped Classical in
noncomputable def growthRows (G U : Finset (Finset α)) :=
  G.filter (ForcesGrowth G U)

@[simp] theorem mem_growthRows : A ∈ growthRows G U ↔ A ∈ G ∧ ForcesGrowth G U A := by
  simp [growthRows]

theorem growth_matching (hc : SupClosed (↑G : Set (Finset α)))
    (hs : ∀ A ∈ U, ∀ B ∈ G, A ∪ B ∈ U) :
    ∃ f : Finset α → Finset α, Set.InjOn f (↑(G \ growthRows G U) : Set (Finset α)) ∧
      ∀ A ∈ G \ growthRows G U, f A ∈ U ∧ A ⊆ f A ∧ ∀ B ∈ G, B ⊆ f A → B ⊆ A := by
  classical
  have he : ∀ A ∈ G \ growthRows G U,
      ∃ V ∈ U, A ⊆ V ∧ ∀ B ∈ G, B ⊆ V → B ⊆ A := by
    intro A ha
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    have hh : ¬ ForcesGrowth G U A := fun h => hn (mem_growthRows.mpr ⟨ha, h⟩)
    unfold ForcesGrowth at hh
    push Not at hh
    obtain ⟨R, hr, hm⟩ := hh
    refine ⟨R ∪ A, hs R hr A ha, subset_union_right, ?_⟩
    intro B hb hbr
    by_contra ht
    have hne : A ⊂ A ∪ B := ⟨subset_union_left, fun hh => ht (subset_union_right.trans hh)⟩
    exact hm _ (hc ha hb) hne (union_subset subset_union_left (by rwa [union_comm]))
  choose! f hf using he
  refine ⟨f, ?_, hf⟩
  intro A ha B hb he
  exact Subset.antisymm
    ((hf B hb).2.2 A (mem_sdiff.mp ha).1 (he ▸ (hf A ha).2.1))
    ((hf A ha).2.2 B (mem_sdiff.mp hb).1 (he ▸ (hf B hb).2.1))

theorem growth_degree (hc : SupClosed (↑G : Set (Finset α)))
    (hs : ∀ A ∈ U, ∀ B ∈ G, A ∪ B ∈ U) (x : α) :
    degree G x ≤ degree U x + degree (growthRows G U) x := by
  obtain ⟨f, hi, hf⟩ := growth_matching hc hs
  have hd : degree (G \ growthRows G U) x ≤ degree U x := by
    refine card_le_card_of_injOn f ?_ (hi.mono (filter_subset _ _))
    intro A ha
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(hf A ha).1, (hf A ha).2.1 hx⟩
  have hh : growthRows G U ⊆ G := fun _ h => (mem_growthRows.mp h).1
  have := degree_partition hh x
  omega

theorem MinimalTight.growth (h : MinimalTight F) (s : EqualSections F G U) :
    ∃ i ∈ ground G, G.card < 2 * degree G i ∧
      2 * degree G i ≤ G.card + degree (growthRows G U) i := by
  obtain ⟨i, hi, he⟩ := h.base_large s
  refine ⟨i, hi, he, ?_⟩
  have := growth_degree s.base s.absorb i
  have := s.counts i
  have := s.equal
  have := s.total
  have := h.small i
  omega

end Frankl
