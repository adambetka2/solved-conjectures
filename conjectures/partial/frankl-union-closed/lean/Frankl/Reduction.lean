module

public import Frankl.Statement
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Finset
open scoped Classical

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α]

def ground (F : Finset (Finset α)) : Finset α := F.biUnion id

def degree (F : Finset (Finset α)) (x : α) : ℕ := (F.filter fun A => x ∈ A).card

@[simp] theorem mem_ground {x : α} {F : Finset (Finset α)} :
    x ∈ ground F ↔ ∃ A ∈ F, x ∈ A := mem_biUnion

theorem ground_mono {F G : Finset (Finset α)} (h : G ⊆ F) : ground G ⊆ ground F := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_ground.mp hx
  exact mem_ground.mpr ⟨A, h hA, hxA⟩

theorem degree_mono {F G : Finset (Finset α)} (h : G ⊆ F) (x : α) :
    degree G x ≤ degree F x := card_le_card (filter_subset_filter _ h)

@[simp] theorem degree_pos {F : Finset (Finset α)} {x : α} :
    0 < degree F x ↔ x ∈ ground F := by
  simp [degree, card_pos, Finset.Nonempty]

theorem ground_nonempty_of_card {F : Finset (Finset α)} (h : 1 < F.card) :
    (ground F).Nonempty := by
  by_contra hn
  have he : ∀ A ∈ F, A = ∅ := by
    intro A hA
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hn ⟨x, mem_ground.mpr ⟨A, hA, hx⟩⟩
  exact h.not_ge (card_le_one.mpr fun A hA B hB => (he A hA).trans (he B hB).symm)

structure Counterexample (F : Finset (Finset α)) : Prop where
  closed : SupClosed (↑F : Set (Finset α))
  used : (ground F).Nonempty
  small : ∀ x, 2 * degree F x < F.card

structure Smallest (F : Finset (Finset α)) : Prop extends Counterexample F where
  rows : ∀ G : Finset (Finset α), Counterexample G → F.card ≤ G.card
  width : ∀ G : Finset (Finset α), Counterexample G → G.card = F.card →
    (ground F).card ≤ (ground G).card

theorem Counterexample.size {F : Finset (Finset α)} (h : Counterexample F) :
    2 < F.card := by
  obtain ⟨x, hx⟩ := h.used
  have hp := degree_pos.mpr hx
  have hs := h.small x
  omega

theorem smallest_exists (h : ∃ F : Finset (Finset α), Counterexample F) :
    ∃ F : Finset (Finset α), Smallest F := by
  have ex : ∃ m : ℕ, ∃ F : Finset (Finset α), Counterexample F ∧ F.card = m := by
    obtain ⟨F, hF⟩ := h
    exact ⟨_, F, hF, rfl⟩
  have ex' : ∃ n : ℕ, ∃ F : Finset (Finset α),
      Counterexample F ∧ F.card = Nat.find ex ∧ (ground F).card = n := by
    obtain ⟨F, hF, hm⟩ := Nat.find_spec ex
    exact ⟨_, F, hF, hm, rfl⟩
  obtain ⟨F, hF, hm, hn⟩ := Nat.find_spec ex'
  refine ⟨F, hF, ?_, ?_⟩
  · intro G hG
    rw [hm]
    exact Nat.find_min' ex ⟨G, hG, rfl⟩
  · intro G hG he
    rw [hn]
    exact Nat.find_min' ex' ⟨G, hG, he.trans hm, rfl⟩

theorem finite_trace (F : Finset (Set α)) (x : α) :
    ∃ S : Finset α, x ∈ S ∧ Set.InjOn (fun A : Set α => S.filter (· ∈ A)) ↑F := by
  have diff : ∀ A B : Set α, ∃ y : α, (y ∈ A ↔ y ∈ B) → A = B := by
    intro A B
    by_cases h : A = B
    · exact ⟨x, fun _ => h⟩
    · have h' : ¬ ∀ y, y ∈ A ↔ y ∈ B := fun he => h (Set.ext he)
      obtain ⟨y, hy⟩ := not_forall.mp h'
      exact ⟨y, fun he => (hy he).elim⟩
  choose witness hw using diff
  let S := insert x (F.biUnion fun A => F.image (witness A))
  refine ⟨S, mem_insert_self _ _, ?_⟩
  intro A hA B hB he
  have hwS : witness A B ∈ S :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, mem_image_of_mem (witness A) hB⟩)
  apply hw A B
  simpa only [mem_filter, hwS, true_and] using
    (congrArg (fun T => witness A B ∈ T) he).to_iff

theorem from_sets (F : Finset (Set α)) (hF : SupClosed (↑F : Set (Set α)))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hbad : ¬ ∃ x : α, F.card ≤ 2 * (F.filter fun A => x ∈ A).card) :
    ∃ G : Finset (Finset α), Counterexample G := by
  obtain ⟨A, hA, x, hx⟩ := hne
  obtain ⟨S, hxS, hinj⟩ := finite_trace F x
  let f := fun A : Set α => S.filter (· ∈ A)
  refine ⟨F.image f, ?_, ?_, ?_⟩
  · intro U hU V hV
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hU
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hV
    refine mem_image.mpr ⟨B ∪ C, hF hB hC, ?_⟩
    ext z
    simp [f, and_or_left]
  · exact ⟨x, mem_ground.mpr ⟨f A, mem_image_of_mem f hA, mem_filter.mpr ⟨hxS, hx⟩⟩⟩
  · intro z
    have hz : (F.image f).card = F.card := card_image_of_injOn hinj
    rw [hz, degree, filter_image]
    have hsub : F.filter (fun B => z ∈ f B) ⊆ F.filter (fun B => z ∈ B) := by
      intro B hB
      exact mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_filter.mp (mem_filter.mp hB).2).2⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_image_le.trans (card_le_card hsub)))
      (lt_of_not_ge fun h => hbad ⟨z, h⟩)

theorem Counterexample.refutes {F : Finset (Finset α)} (h : Counterexample F) :
    ¬ Conjecture.{u} := by
  intro hc
  let f := fun A : Finset α => (↑A : Set α)
  have hinj : Function.Injective f := fun _ _ he => Finset.coe_injective he
  have hclosed : SupClosed (↑(F.image f) : Set (Set α)) := by
    intro U hU V hV
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hU
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hV
    exact mem_image.mpr ⟨B ∪ C, h.closed hB hC, coe_union B C⟩
  obtain ⟨x, hx⟩ := h.used
  obtain ⟨A, hA, hxA⟩ := mem_ground.mp hx
  obtain ⟨y, hy⟩ := hc α (F.image f) hclosed ⟨f A, mem_image_of_mem f hA, x, hxA⟩
  rw [card_image_of_injective _ hinj, filter_image, card_image_of_injective _ hinj] at hy
  exact (h.small y).not_ge (by simpa [f, degree] using hy)

theorem conjecture_iff :
    Conjecture.{u} ↔ ∀ (β : Type u) [DecidableEq β] (F : Finset (Finset β)), ¬ Smallest F := by
  constructor
  · intro h β _ F hF
    exact hF.toCounterexample.refutes h
  · intro h β F hF hne
    by_contra hbad
    obtain ⟨G, hG⟩ := smallest_exists (from_sets F hF hne hbad)
    exact h β G hG

end Frankl
