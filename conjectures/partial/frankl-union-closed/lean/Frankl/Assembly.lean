module

public import Frankl.ControlledProducts

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

namespace Phase

variable {Z : ι → ι → ι → Finset (Finset α)} {m n : ℕ}

open scoped Classical

def singles (C : ι → Finset (Finset α)) := univ.biUnion C

noncomputable def doubles (C : ι → Finset (Finset α)) :=
  univ.biUnion fun i => univ.biUnion fun j => if i ≠ j then C i ⊻ C j else ∅

noncomputable def triples (Z : ι → ι → ι → Finset (Finset α)) :=
  univ.biUnion fun i => univ.biUnion fun j => univ.biUnion fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then Z i j k else ∅

noncomputable def assembled (C : ι → Finset (Finset α)) (Z : ι → ι → ι → Finset (Finset α)) :=
  singles C ∪ doubles C ∪ triples Z

@[simp] theorem mem_singles : A ∈ singles C ↔ ∃ i, A ∈ C i := by
  simp [singles]

omit [DecidableEq α] in
theorem mem_choice (p : Prop) [Decidable p] (A : Finset α) (F : Finset (Finset α)) :
    A ∈ (if p then F else ∅) ↔ p ∧ A ∈ F := by
  by_cases hp : p <;> simp [hp]

@[simp] theorem mem_doubles :
    A ∈ doubles C ↔ ∃ i j, i ≠ j ∧ A ∈ C i ⊻ C j := by
  simp only [doubles, mem_biUnion, mem_univ, true_and, mem_choice]

@[simp] theorem mem_triples :
    A ∈ triples Z ↔ ∃ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ A ∈ Z i j k := by
  simp only [triples, mem_biUnion, mem_univ, true_and, mem_choice]

theorem mem_assembled :
    A ∈ assembled C Z ↔ (A ∈ singles C ∨ A ∈ doubles C) ∨ A ∈ triples Z := by
  simp only [assembled, mem_union]

theorem Control.bounded (h : Control C Z U) : assembled C Z ⊆ U := by
  intro X hx
  rcases mem_assembled.mp hx with (ha | ha) | ha
  · obtain ⟨i, hi⟩ := mem_singles.mp ha
    exact h.within _ hi
  · obtain ⟨i, j, -, hi⟩ := mem_doubles.mp ha
    obtain ⟨A, ha', B, hb, rfl⟩ := mem_sups.mp hi
    exact h.ambient (h.within i ha') (h.within j hb)
  · obtain ⟨i, j, k, -, hi⟩ := mem_triples.mp ha
    exact h.bound i j k hi

theorem Control.triple_absorb (h : Control C Z U) (ha : A ∈ triples Z) (hb : B ∈ U) :
    A ∪ B ∈ assembled C Z := by
  obtain ⟨i, j, k, hd, he⟩ := mem_triples.mp ha
  exact mem_assembled.mpr (.inr (mem_triples.mpr ⟨i, j, k, hd, h.absorb i j k A he B hb⟩))

theorem Control.adjoin (h : Control C Z U) (ha : A ∈ assembled C Z) (hb : B ∈ singles C) :
    A ∪ B ∈ assembled C Z := by
  obtain ⟨k, hk⟩ := mem_singles.mp hb
  rcases mem_assembled.mp ha with (ha | ha) | ha
  · obtain ⟨i, hi⟩ := mem_singles.mp ha
    refine mem_assembled.mpr (.inl ?_)
    by_cases he : i = k
    · subst k
      exact .inl (mem_singles.mpr ⟨i, h.closed i hi hk⟩)
    · exact .inr (mem_doubles.mpr ⟨i, k, he, sup_mem_sups hi hk⟩)
  · obtain ⟨i, j, hne, hi⟩ := mem_doubles.mp ha
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_sups.mp hi
    by_cases hik : i = k
    · subst k
      change L ∪ M ∪ B ∈ _
      rw [union_right_comm]
      exact mem_assembled.mpr (.inl (.inr (mem_doubles.mpr
        ⟨i, j, hne, sup_mem_sups (h.closed i hl hk) hm⟩)))
    by_cases hjk : j = k
    · subst k
      change L ∪ M ∪ B ∈ _
      rw [union_assoc]
      exact mem_assembled.mpr (.inl (.inr (mem_doubles.mpr
        ⟨i, j, hne, sup_mem_sups hl (h.closed j hm hk)⟩)))
    exact mem_assembled.mpr (.inr (mem_triples.mpr
      ⟨i, j, k, ⟨hne, hik, hjk⟩, h.triple i j k L hl M hm B hk⟩))
  · exact h.triple_absorb ha (h.within _ hk)

theorem Control.assembled_closed (h : Control C Z U) :
    SupClosed (↑(assembled C Z) : Set (Finset α)) := by
  intro A ha B hb
  change A ∪ B ∈ assembled C Z
  rcases mem_assembled.mp hb with (hb | hb) | hb
  · exact h.adjoin ha hb
  · obtain ⟨i, j, -, hi⟩ := mem_doubles.mp hb
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_sups.mp hi
    change A ∪ (L ∪ M) ∈ _
    rw [← union_assoc]
    exact h.adjoin (h.adjoin ha (mem_singles.mpr ⟨i, hl⟩)) (mem_singles.mpr ⟨j, hm⟩)
  · rw [union_comm]
    exact h.triple_absorb hb (h.bounded ha)

end Phase

end Frankl
