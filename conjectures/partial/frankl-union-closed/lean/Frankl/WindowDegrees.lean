module

public import Frankl.WindowFamily

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace Window


variable {α : Type} [DecidableEq α] [Fintype α]

theorem base_card (α : Type) [DecidableEq α] [Fintype α] :
    (base α).card = 2 ^ Fintype.card α - 1 := by
  rw [base, tensor_card, card_singleton, mul_one, lower_card]

theorem base_first (i : α) : degree (base α) (.inl i) = 2 ^ (Fintype.card α - 1) - 1 := by
  rw [base, tensor_left, card_singleton, mul_one, lower_degree]

theorem base_second (α : Type) [DecidableEq α] [Fintype α] (j : Z) :
    degree (base α) (.inr j) = 0 := by
  rw [base, tensor_right]
  simp [degree]

theorem branch_card (j : Z) : (branch j).card = 2^97 := by
  rw [branch, tensor_card, card_singleton, mul_one, box_card]

theorem branch_first (i : P) (j : Z) : degree (branch j) (.inl i) = weight i j * 2^96 := by
  rw [branch, tensor_left, card_singleton, mul_one, box_degree]

omit [Fintype α] in
theorem one_row (A : Finset α) (x : α) : degree {A} x = if x ∈ A then 1 else 0 := by
  by_cases h : x ∈ A
  · rw [degree, filter_singleton]
    simp [h]
  · simp [degree, h]

theorem branch_second (i j : Z) : degree (branch j) (.inr i) = if i = j then 2^97 else 0 := by
  rw [branch, tensor_right, box_card]
  rw [one_row]
  simp [mul_ite]

theorem all_degree (x : α) :
    degree (univ : Finset α).powerset x = 2 ^ (Fintype.card α - 1) := by
  rw [show (univ : Finset α).powerset = Icc ∅ univ by ext; simp, through x (mem_univ _) (empty_subset _)]
  simp

section

variable (β : Type) [DecidableEq β] [Fintype β]

theorem whole_card (α : Type) [DecidableEq α] [Fintype α] :
    (tensor ({univ} : Finset (Finset α)) (univ : Finset β).powerset).card = 2 ^ Fintype.card β := by
  rw [tensor_card, card_singleton, one_mul, card_powerset, card_univ]

theorem whole_first (x : α) : degree
    (tensor ({univ} : Finset (Finset α)) (univ : Finset β).powerset) (.inl x) =
    2 ^ Fintype.card β := by
  rw [tensor_left, one_row, card_powerset, card_univ]
  simp

theorem whole_second (x : α) : degree
    (tensor ({univ} : Finset (Finset β)) (univ : Finset α).powerset) (.inr x) =
    2 ^ (Fintype.card α - 1) := by
  rw [tensor_right, card_singleton, one_mul, all_degree]

end

theorem inputs_card : inputs.card = 2^98 := whole_card Z T

theorem inputs_first (i : T) : degree inputs (.inl i) = 2^98 := whole_first Z i

theorem inputs_second (i : Z) : degree inputs (.inr i) = 2^97 := whole_second T i

attribute [local irreducible] base inputs branch

theorem separate : (↑(univ : Finset Z) : Set Z).PairwiseDisjoint branch := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun A ha hb => ?_
  obtain ⟨L, _, rfl⟩ := branch_mem.mp ha
  obtain ⟨R, _, h⟩ := branch_mem.mp hb
  have he := (congrArg (fun S => Sum.inr i ∈ S) h).to_iff
  simp [hij] at he

theorem source_split : Disjoint (base P) branches := by
  refine disjoint_left.mpr fun A ha hb => ?_
  obtain ⟨L, _, rfl⟩ := base_mem.mp ha
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp hb
  obtain ⟨R, _, h⟩ := branch_mem.mp hj
  have he := (congrArg (fun S => Sum.inr j ∈ S) h).to_iff
  simp at he

theorem left_split : Disjoint (base T) inputs := by
  refine disjoint_left.mpr fun A ha hb => ?_
  obtain ⟨L, hl, rfl⟩ := base_mem.mp ha
  obtain ⟨R,h⟩ := inputs_mem.mp hb
  apply hl
  ext i
  simpa only [inl_mem_disjSum] using (congrArg (fun S => Sum.inl i ∈ S) h).to_iff

theorem source_card : source.card = 2^104 + 2^98 - 1 := by
  rw [source, card_union_of_disjoint source_split, base_card, branches, card_biUnion separate]
  simp only [branch_card, sum_const, smul_eq_mul, card_univ, P, Z, Fintype.card_sum, Fintype.card_fin]
  norm_num

theorem left_card : left.card = 2^104 + 2^98 - 1 := by
  rw [left, card_union_of_disjoint left_split, base_card, inputs_card]
  norm_num [T, P, Z]

omit [Fintype α] in
theorem degree_add {D E : Finset (Finset α)} (h : Disjoint D E) (x : α) :
    degree (D ∪ E) x = degree D x + degree E x := by
  rw [degree, filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

omit [Fintype α] in
theorem degree_parts {β : Type} [Fintype β] {f : β → Finset (Finset α)}
    (hd : (↑(univ : Finset β) : Set β).PairwiseDisjoint f) (x : α) :
    degree (univ.biUnion f) x = ∑ j, degree (f j) x := by
  unfold degree
  rw [filter_biUnion, card_biUnion]
  exact fun i hi j hj hn => (hd hi hj hn).mono (filter_subset _ _) (filter_subset _ _)

theorem source_degree (x : P ⊕ Z) :
    degree source x = degree (base P) x + ∑ j, degree (branch j) x := by
  exact (degree_add source_split x).trans (congrArg (degree (base P) x + ·) (degree_parts separate x))

end Window

end Frankl
