module

public import Frankl.WindowCounts

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace Window


variable {α : Type} [DecidableEq α] [Fintype α]

def base (α : Type) [DecidableEq α] [Fintype α] :=
  tensor (lower α) ({∅} : Finset (Finset Z))

def branch (j : Z) := tensor (box j) ({{j}} : Finset (Finset Z))

def branches := univ.biUnion branch

def source := base P ∪ branches

def inputs := tensor ({univ} : Finset (Finset T)) (univ : Finset Z).powerset

def left := base T ∪ inputs

theorem base_mem {A : Finset (α ⊕ Z)} : A ∈ base α ↔
    ∃ B : Finset α, B ≠ univ ∧ A = B.disjSum (∅ : Finset Z) := by
  simp [base, mem_tensor, lower_mem]

theorem branch_mem {j : Z} {A : Finset (P ⊕ Z)} : A ∈ branch j ↔
    ∃ B ∈ box j, A = B.disjSum {j} := by
  simp [branch, mem_tensor]

theorem inputs_mem {A : Finset Point} : A ∈ inputs ↔
    ∃ B : Finset Z, A = (univ : Finset T).disjSum B := by
  simp [inputs, mem_tensor]

theorem proper_box {B : Finset P} {j : Z} (hb : B ∈ box j) : B ≠ univ := by
  intro he
  subst B
  exact (masks j).2.2 (Subset.antisymm (subset_univ _) (mem_Icc.mp hb).2)

theorem base_inter {A : Finset (α ⊕ Z)} (ha : A ∈ base α)
    (B : Finset (α ⊕ Z)) : A ∩ B ∈ base α := by
  obtain ⟨L, hl, rfl⟩ := base_mem.mp ha
  refine base_mem.mpr ⟨L.filter (fun x => Sum.inl x ∈ B), ?_, ?_⟩
  · intro he
    exact hl (Subset.antisymm (subset_univ _) (he ▸ filter_subset _ _))
  · ext x
    cases x <;> simp

attribute [local irreducible] base inputs branch

theorem source_inter {A B} (ha : A ∈ source) (hb : B ∈ source) : A ∩ B ∈ source := by
  unfold source branches at *
  rcases mem_union.mp ha with ha | ha
  · exact mem_union_left _ (base_inter ha _)
  rcases mem_union.mp hb with hb | hb
  · rw [inter_comm]
    exact mem_union_left _ (base_inter hb _)
  obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
  obtain ⟨j, -, hb⟩ := mem_biUnion.mp hb
  obtain ⟨L, hl, rfl⟩ := branch_mem.mp ha
  obtain ⟨R, hr, rfl⟩ := branch_mem.mp hb
  by_cases he : i = j
  · subst j
    refine mem_union_right _ (mem_biUnion.mpr ⟨i,hi,branch_mem.mpr ⟨L ∩ R, ?_, ?_⟩⟩)
    · exact mem_Icc.mpr ⟨subset_inter (mem_Icc.mp hl).1 (mem_Icc.mp hr).1,
        inter_subset_left.trans (mem_Icc.mp hl).2⟩
    · ext x
      cases x <;> simp
  · refine mem_union_left _ (base_mem.mpr ⟨L ∩ R, ?_, ?_⟩)
    · exact fun h => proper_box hl (Subset.antisymm (subset_univ _) (h ▸ inter_subset_left))
    · ext x
      cases x with
      | inl x => simp
      | inr x => simp; grind

theorem left_closed : SupClosed (↑left : Set (Finset Point)) := by
  have hh (A : Finset Point) {B : Finset Point} (hb : B ∈ inputs) : A ∪ B ∈ left := by
    obtain ⟨R,rfl⟩ := inputs_mem.mp hb
    refine mem_union_right _ (inputs_mem.mpr ⟨R ∪ univ.filter (fun x => Sum.inr x ∈ A), ?_⟩)
    ext x
    cases x <;> simp [or_comm]
  intro A ha B hb
  change A ∈ base T ∪ inputs at ha
  change B ∈ base T ∪ inputs at hb
  rcases mem_union.mp hb with hb | hb
  · rcases mem_union.mp ha with ha | ha
    · obtain ⟨L, -, rfl⟩ := base_mem.mp ha
      obtain ⟨R, -, rfl⟩ := base_mem.mp hb
      change _ ∪ _ ∈ left
      rw [disjSum_union, union_empty]
      by_cases he : L ∪ R = univ
      · exact mem_union_right _ (inputs_mem.mpr ⟨∅, by rw [he]⟩)
      · exact mem_union_left _ (base_mem.mpr ⟨_, he, rfl⟩)
    · exact sup_comm B A ▸ hh B ha
  · exact hh A hb

end Window

end Frankl
