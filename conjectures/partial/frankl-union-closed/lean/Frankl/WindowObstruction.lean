module

public import Frankl.WindowBalance

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace Window


def variants : Finset (Finset Z) :=
  insert univ (univ.image fun j : Z => univ.erase j)

def narrow := tensor ({univ} : Finset (Finset T)) variants

def cube (α : Type) [DecidableEq α] [Fintype α] := (univ : Finset α).powerset

theorem cube_count (α : Type) [DecidableEq α] [Fintype α] :
    (cube α).card = 2 ^ Fintype.card α := by rw [cube, card_powerset, card_univ]

def wide := tensor (cube T) variants

attribute [local irreducible] left inputs base branch wide right

theorem single_gap {B : Finset Point} (hb : B ∈ right) :
    ∃ j : Z, ∀ i : Z, i ≠ j → Sum.inr i ∈ B := by
  unfold right at hb
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
  unfold source branches at hs
  rcases mem_union.mp hs with ha | ha
  · obtain ⟨A, -, rfl⟩ := base_mem.mp ha
    exact ⟨0, fun i _ => by simp [missing, project]⟩
  · obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
    obtain ⟨A, -, rfl⟩ := branch_mem.mp hj
    exact ⟨j, fun i hi => mem_filter.mpr ⟨mem_univ _, by simp [project, hi]⟩⟩

theorem shape {B : Finset Point} (hb : B ∈ right) (A : Finset Point) :
    ∃ S ∈ variants, ∀ i : Z, i ∈ S ↔ Sum.inr i ∈ A ∪ B := by
  obtain ⟨j,hj⟩ := single_gap hb
  by_cases hx : Sum.inr j ∈ A ∪ B
  · refine ⟨univ, mem_insert_self _ _, fun i => iff_of_true (mem_univ i) ?_⟩
    by_cases he : i = j
    · exact he.symm ▸ hx
    · exact mem_union_right _ (hj i he)
  · refine ⟨univ.erase j, mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)), fun i => ?_⟩
    by_cases he : i = j
    · subst i
      simp [hx]
    · exact iff_of_true (mem_erase.mpr ⟨he, mem_univ i⟩) (mem_union_right _ (hj i he))

theorem thin : inputs ⊻ right ⊆ narrow := by
  intro X hx
  obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp hx
  obtain ⟨S, hs, he⟩ := shape hb A
  refine mem_tensor.mpr ⟨univ, mem_singleton_self _, S, hs, ?_⟩
  change A ∪ B = _
  ext x
  cases x with
  | inl i =>
    obtain ⟨R, rfl⟩ := inputs_mem.mp ha
    simp
  | inr i => simp only [inr_mem_disjSum, he]

theorem full_mem {α : Type} [DecidableEq α] [Fintype α] {L : Finset α}
    {B : Finset Z} (hb : B ∈ variants) :
    L.disjSum B ∈ tensor (cube α) variants :=
  mem_tensor.mpr ⟨L, mem_powerset.mpr (subset_univ _), B, hb, rfl⟩

attribute [local irreducible] cube

theorem wide_mem {A : Finset Point} {S : Finset Z} (hs : S ∈ variants)
    (he : ∀ i : Z, i ∈ S ↔ Sum.inr i ∈ A) : A ∈ wide := by
  let L : Finset T := univ.filter (fun i => Sum.inl i ∈ A)
  have heq : A = L.disjSum S := by
    ext x
    cases x with
    | inl i => simp [L]
    | inr i => simp only [inr_mem_disjSum, he]
  rw [heq]
  unfold wide
  exact full_mem (α := T) (L := L) hs

theorem total (F : Finset (Finset Point)) : F ⊻ right ⊆ wide := by
  intro X hx
  obtain ⟨A,ha,B,hb,heq⟩ := mem_sups.mp hx
  clear hx ha
  obtain ⟨S, hs, he⟩ := shape hb A
  rw [← heq]
  exact wide_mem hs he

theorem variant_count : variants.card ≤ 99 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

theorem tight_count : narrow.card ≤ 99 := by
  rw [narrow, tensor_card, card_singleton, one_mul]
  exact variant_count

theorem wide_count : wide.card ≤ 2^104 * 99 := by
  rw [wide, tensor_card, cube_count]
  exact Nat.mul_le_mul (by norm_num [T,P,Z]) variant_count

theorem within : inputs ⊆ left := by
  unfold left
  exact subset_union_right

theorem no_flip {s : Finset Point → Finset Point} (hf : Exchange.Flip left s) :
    ¬ Exchange.Code left right s 2 := by
  intro h
  have he := (Exchange.two_positions hf h within thin (total left)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 tight_count) wide_count)
  rw [inputs_card] at he
  norm_num at he

theorem unrestricted : left.card ≤ (left ⊻ right).card := by
  have hz : (∅ : Finset Point) ∈ left := by
    unfold left
    refine mem_union_left _ (base_mem.mpr ⟨∅, ?_, ?_⟩)
    · exact fun he => notMem_empty (Sum.inr 0 : T) (he.symm ▸ mem_univ _)
    · ext x
      cases x <;> simp
  rw [same_size]
  apply card_le_card
  intro A ha
  exact mem_sups.mpr ⟨∅,hz,A,ha,empty_union _⟩

end Window

end Frankl
