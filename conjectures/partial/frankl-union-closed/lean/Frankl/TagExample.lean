module

public import Frankl.RetainedRows

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace TagExample

def left : Finset (Finset (Fin 5)) :=
  {∅, {3}, {4}, {3,4}, {2,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,3,4}}

def right : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {0,2}, {1,2}, {0,1}, {0,1,2}, {0,1,3,4}, {0,1,2,3,4}}

def inputs : Finset (Finset (Fin 5)) :=
  {{2,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,3,4}}

def outputs : Finset (Finset (Fin 5)) :=
  {{0,2,3,4}, {1,2,3,4}, {0,1,2,3,4}}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem balanced : EqualPair left right := by
  have hf : ∀ A ∈ left, ∀ B ∈ left, A ∪ B ∈ left := by decide +kernel
  have hg : ∀ A ∈ right, ∀ B ∈ right, A ∪ B ∈ right := by decide +kernel
  have hd : ∀ i, degree left i + degree right i = left.card := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, fun A ha B hb => hf A ha B hb,
    fun A ha B hb => hg A ha B hb, by decide +kernel, fun i _ => hd i⟩

theorem cover : ∀ A ∈ inputs, ∀ X ∈ left ⊻ right, A ⊆ X → X ∈ outputs := by
  intro A ha X hx hs
  obtain ⟨B, _, D, hd, rfl⟩ := mem_sups.mp hx
  have h₁ : ∀ S ∈ inputs, ({2,3,4} : Finset (Fin 5)) ⊆ S := by decide +kernel
  have h₂ : ∀ S ∈ right, 0 ∈ S ∨ 1 ∈ S := by decide +kernel
  have he : ∀ S : Finset (Fin 5), {2,3,4} ⊆ S → (0 ∈ S ∨ 1 ∈ S) → S ∈ outputs := by
    decide +kernel
  exact he _ ((h₁ A ha).trans hs) ((h₂ D hd).imp (mem_union_right B) (mem_union_right B))

theorem three_blocks :
    EqualPair (copies left 3) (copies right 3) ∧
    ¬ Retaining (copies left 3) (copies left 3 ⊻ copies right 3) 2 := by
  refine ⟨balanced.power 2, fun h => ?_⟩
  have hh := h.power_capacity (by decide +kernel : inputs ⊆ left) cover
  rw [copies_card, copies_card] at hh
  exact (by decide +kernel : ¬ inputs.card ^ 3 ≤ outputs.card ^ 3 * 2) hh

theorem finite_labels (k : ℕ) :
    ∃ n : ℕ, EqualPair (copies left (n+1)) (copies right (n+1)) ∧
      ¬ Retaining (copies left (n+1)) (copies left (n+1) ⊻ copies right (n+1)) k := by
  obtain ⟨n, hn⟩ := label_gap (by decide +kernel : outputs.card < inputs.card) k
  exact ⟨n, balanced.power n, fun h => hn.not_ge
    (h.power_capacity (by decide +kernel : inputs ⊆ left) cover)⟩

end TagExample

end Frankl
