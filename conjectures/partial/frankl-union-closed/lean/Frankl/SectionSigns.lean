module

public import Frankl.SectionCube

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T D E : Finset (Finset α)} {C : Finset α}

theorem MinimalTight.base_large (h : MinimalTight F) (s : EqualSections F G U) :
    ∃ i ∈ ground G, G.card < 2 * degree G i := by
  by_contra! hh
  have ht : Tight G := by
    refine ⟨(s.used h.nonempty).1, s.base, ?_⟩
    intro i
    by_cases hi : i ∈ ground G
    · exact hh _ hi
    · rw [← degree_pos] at hi
      omega
  obtain ⟨-, hb, T, ht, hT, he, hc⟩ := h.smaller _ (s.small h.nonempty).1 ht
  have hp : ∀ i ∈ ground T, 2 * degree U i ≤ U.card := by
    intro i hi
    have := hb i (he ▸ hi)
    have := s.counts i
    have := h.small i
    have := s.total
    omega
  have hu : ∀ A ∈ U, ∀ C ∈ T, A ∪ C ∈ U :=
    fun _ ha _ hc => s.absorb _ ha _ (ht hc)
  exact h.variation s he.ge hp (hT.fixed hu (s.used h.nonempty).2 hp (hc ▸ s.equal.ge))

theorem MinimalTight.upper_large (h : MinimalTight F) (s : EqualSections F G U)
    (hw : ground G ⊆ W) (hf : ∃ R, ∀ A ∈ U, A \ W = R) :
    ∃ i ∈ W, U.card < 2 * degree U i := by
  by_contra! hh
  exact h.variation s hw hh hf

def BothSigns (F : Finset (Finset α)) (x : α) : Prop :=
  ∃ i ∈ ground F, ∃ j ∈ ground F, i ≠ x ∧ j ≠ x ∧ i ≠ j ∧
    degree F x < 2 * degree (F.filter fun A => x ∉ A) i ∧
    degree F x < 2 * degree (F.filter fun A => x ∈ A) j

theorem MinimalTight.signs (h : MinimalTight F) (he : 2 * degree F x = F.card) :
    BothSigns F x := by
  have hs := EqualSections.split h.closed he
  let W := (ground F).erase x
  have hw : ground (F.filter (fun A => x ∉ A)) ⊆ W := by
    intro i hi
    obtain ⟨A, ha, hx⟩ := mem_ground.mp hi
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨fun h => hn (h ▸ hx), mem_subset_ground ha hx⟩
  have hf : ∃ R, ∀ A ∈ F.filter (fun A => x ∈ A), A \ W = R := by
    refine ⟨{x}, ?_⟩
    intro A ha
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    ext i
    simp only [W, mem_sdiff, mem_erase, mem_singleton]
    have := fun hia : i ∈ A => mem_subset_ground ha hia
    by_cases h : i = x
    · subst i
      simp [hx]
    tauto
  obtain ⟨i, hi, hgi⟩ := h.base_large hs
  obtain ⟨j, hj, huj⟩ := h.upper_large hs hw hf
  obtain ⟨hix, hi⟩ := mem_erase.mp (hw hi)
  obtain ⟨hjx, hj⟩ := mem_erase.mp hj
  rw [hs.equal] at hgi
  refine ⟨i, hi, j, hj, hix, hjx, ?_, hgi, huj⟩
  intro hij
  subst j
  have := hs.counts i
  have := h.small i
  unfold degree at he
  omega

end Frankl
