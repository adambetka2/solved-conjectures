module

public import Frankl.EscapingRows

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}

theorem EqualPair.mirror (h : EqualPair F G) :
    EqualPair (tensor F G) (tensor G F) := by
  refine ⟨Phase.tensor_holds h.left h.right, Phase.tensor_holds h.right h.left,
    tensor_closed h.first h.second, tensor_closed h.second h.first, ?_, ?_⟩
  · rw [tensor_card, tensor_card, Nat.mul_comm]
  have hx {A B : Finset (Finset α)} {p : Finset (α ⊕ α)} (hp : p ∈ tensor A B)
      (i : α ⊕ α) (hi : i ∈ p) : Sum.elim id id i ∈ ground A ∪ ground B := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_tensor.mp hp
    cases i with
    | inl i => exact mem_union_left _ (subset_top ha (inl_mem_disjSum.mp hi))
    | inr i => exact mem_union_right _ (subset_top hb (inr_mem_disjSum.mp hi))
  intro i hi
  have he : Sum.elim id id i ∈ ground F ∪ ground G := by
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨A, ha, hi⟩ := mem_ground.mp hi
      exact hx ha _ hi
    · obtain ⟨A, ha, hi⟩ := mem_ground.mp hi
      rw [union_comm]
      exact hx ha _ hi
  have hh := h.equal _ he
  cases i with
  | inl x =>
    change degree F x + degree G x = _ at hh
    rw [tensor_left, tensor_left, tensor_card, ← h.size, ← Nat.add_mul, hh]
  | inr x =>
    change degree F x + degree G x = _ at hh
    rw [tensor_right, tensor_right, tensor_card, ← h.size, ← Nat.mul_add,
      Nat.add_comm (degree G x), hh]

theorem Exchange.cover_up (hs : ∀ A ∈ U, ∀ B ∈ F, A ∪ B ∈ U)
    (hv : U ⊻ G ⊆ V) (A) (ha : A ∈ U) (X) (hx : X ∈ F ⊻ G) (h : A ⊆ X) : X ∈ V := by
  obtain ⟨B,hb,R,hr,rfl⟩ := mem_sups.mp hx
  apply hv
  refine mem_sups.mpr ⟨_,hs A ha B hb,R,hr,?_⟩
  change A ∪ B ∪ R = B ∪ R
  rw [union_assoc, union_eq_right.mpr h]

theorem Exchange.product_up (hu : ∀ A ∈ U, ∀ B ∈ F, A ∪ B ∈ U)
    (hv : ∀ A ∈ V, ∀ B ∈ G, A ∪ B ∈ V) :
    ∀ A ∈ tensor U V, ∀ B ∈ tensor F G, A ∪ B ∈ tensor U V := by
  intro A ha B hb
  obtain ⟨L,hl,M,hm,rfl⟩ := mem_tensor.mp ha
  obtain ⟨R,hr,S,hs,rfl⟩ := mem_tensor.mp hb
  exact mem_tensor.mpr ⟨_,hu _ hl _ hr,_,hv _ hm _ hs,disjSum_union ..⟩

theorem Exchange.symmetric_escape (hm : ∀ A ∈ U, ∀ B ∈ F, A ∪ B ∈ U)
    (hr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) (hv : U ⊻ G ⊆ V) (ht : F ⊻ G ⊆ C)
    (hV : V.card ≤ 99) (hC : C.card ≤ 2^104 * 99) (hU : U.card = 2^98)
    (hG : G.card = 2^104 + 2^98 - 1) :
    Escape (tensor F G) (tensor G F) (tensor U G) ∧
    Escape (tensor G F) (tensor F G) (tensor G U) := by
  have gap : 4 * (V.card * C.card) * (C.card * C.card) < (U.card * G.card)^2 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hV hC))
      (Nat.mul_le_mul hC hC))
    rw [hU, hG]
    norm_num
  have hh : G ⊻ F ⊆ C := by rw [sups_comm]; exact ht
  constructor
  · apply Exchange.escape (V := tensor V C) (C := tensor C C)
    · apply Exchange.cover_up (Exchange.product_up hm hr)
      rw [Phase.tensor_sups]
      exact tensor_mono hv hh
    · rw [Phase.tensor_sups]
      exact tensor_mono ht hh
    · rw [tensor_card, tensor_card, tensor_card]
      exact gap
  · apply Exchange.escape (V := tensor C V) (C := tensor C C)
    · apply Exchange.cover_up (Exchange.product_up hr hm)
      rw [Phase.tensor_sups]
      exact tensor_mono hh hv
    · rw [Phase.tensor_sups]
      exact tensor_mono hh ht
    · rw [tensor_card, tensor_card, tensor_card, Nat.mul_comm C.card V.card,
        Nat.mul_comm G.card U.card]
      exact gap


namespace Window

attribute [local irreducible] left right inputs wide narrow

def forward : Finset (Finset (Point ⊕ Point)) := tensor left right

def backward : Finset (Finset (Point ⊕ Point)) := tensor right left

theorem symmetric : EqualPair forward backward := balanced.mirror

theorem right_nonempty_rows : (∅ : Finset Point) ∉ right := by
  intro h
  obtain ⟨j,hj⟩ := single_gap h
  by_cases he : j = 0
  · exact notMem_empty _ (hj 1 (by rw [he]; decide))
  · exact notMem_empty _ (hj 0 (Ne.symm he))

theorem neither_empty : (∅ : Finset (Point ⊕ Point)) ∉ forward ∧
    (∅ : Finset (Point ⊕ Point)) ∉ backward := by
  constructor
  · intro h
    obtain ⟨A,-,B,hb,he⟩ := mem_tensor.mp h
    apply right_nonempty_rows
    have hz : B = ∅ := eq_empty_of_forall_notMem fun i hi =>
      notMem_empty (.inr i : Point ⊕ Point) (he.symm ▸ inr_mem_disjSum.mpr hi)
    rwa [← hz]
  · intro h
    obtain ⟨A,ha,B,-,he⟩ := mem_tensor.mp h
    apply right_nonempty_rows
    have hz : A = ∅ := eq_empty_of_forall_notMem fun i hi =>
      notMem_empty (.inl i : Point ⊕ Point) (he.symm ▸ inl_mem_disjSum.mpr hi)
    rwa [← hz]

set_option synthInstance.maxSize 512

theorem symmetric_size : forward.card ≤ (forward ⊻ backward).card := by
  unfold forward backward
  rw [Phase.tensor_sups, tensor_card, tensor_card, sups_comm right left, ← same_size]
  exact Nat.mul_le_mul unrestricted unrestricted

theorem inputs_up : ∀ A ∈ inputs, ∀ B ∈ left, A ∪ B ∈ inputs := by
  intro A ha B _
  obtain ⟨R,rfl⟩ := inputs_mem.mp ha
  refine inputs_mem.mpr ⟨R ∪ univ.filter (fun x => Sum.inr x ∈ B), ?_⟩
  ext x
  cases x <;> simp

theorem right_up : ∀ A ∈ right, ∀ B ∈ right, A ∪ B ∈ right :=
  fun _ ha _ hb => right_closed ha hb

theorem both_escape :
    Exchange.Escape (tensor left right) (tensor right left) (tensor inputs right) ∧
    Exchange.Escape (tensor right left) (tensor left right) (tensor right inputs) := by
  exact Exchange.symmetric_escape (α := Point) (U := inputs) (F := left) (G := right)
    (V := narrow) (C := wide) inputs_up right_up thin (total left)
    tight_count wide_count inputs_card (same_size.symm.trans left_card)

end Window

end Frankl
