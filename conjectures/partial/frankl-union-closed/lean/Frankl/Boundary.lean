module

public import Frankl.Layers

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {ι : Type u} {I : Finset ι} {U J : ι → Finset (Finset α)} {y : α}

def splitRows (U J : ι → Finset (Finset α)) (x : α) (ib : ι × Bool) :=
  if ib.2 then project (U ib.1) x else J ib.1

theorem split_mass (hj : ∀ i ∈ I, (J i).card = (pairs (U i) x).card) :
    mass (I ×ˢ ({true, false} : Finset Bool)) (splitRows U J x) = mass I U := by
  unfold mass
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  simp [splitRows, hj i hi, project_card]

theorem split_count (I : Finset ι) (U J : ι → Finset (Finset α)) (x y : α) :
    countAt (I ×ˢ ({true, false} : Finset Bool)) (splitRows U J x) y =
      ∑ i ∈ I, (degree (project (U i) x) y + degree (J i) y) := by
  unfold countAt
  rw [sum_product]
  exact sum_congr rfl fun i _ => by simp [splitRows]

def cutCapacity (P S : Finset (Finset α)) (y : α) :=
  ((P \ S).filter fun A => y ∉ A).card + degree (S \ P) y

theorem degree_capacity (P S : Finset (Finset α)) (y : α) :
    degree P y + cutCapacity P S y = degree S y + (P \ S).card := by
  have hp := degree_partition (show P ∩ S ⊆ P from inter_subset_left) y
  have hs := degree_partition (show S ∩ P ⊆ S from inter_subset_left) y
  have ha : P \ (P ∩ S) = P \ S := by ext; simp
  have hb : S \ (S ∩ P) = S \ P := by ext; simp
  rw [ha] at hp
  rw [hb, inter_comm] at hs
  have hh : degree (P \ S) y + ((P \ S).filter fun A => y ∉ A).card = (P \ S).card :=
    card_filter_add_card_filter_not _
  unfold cutCapacity
  omega

theorem Narrow.split (h : Narrow F I U) (hx : x ∈ ground F)
    (hK : ∀ i ∈ I, Raised (project F x) (pairs (U i) x) (J i)) :
    ∃ y ∈ (ground F).erase x,
      mass I U ≤ 2 * ∑ i ∈ I, (degree (project (U i) x) y + degree (J i) y) := by
  have hu : ∀ j ∈ (I ×ˢ ({true, false} : Finset Bool)),
      Layer (project F x) (splitRows U J x j) := by
    rintro ⟨i, b⟩ hj
    have hi := (mem_product.mp hj).1
    cases b
    · exact (hK i hi).toLayer
    · exact (h.layers i hi).projected h.closed x
  obtain ⟨y, hy, hv⟩ := h.frequent hx _ _ hu
  rw [split_mass (fun i hi => (hK i hi).size), split_count] at hv
  exact ⟨y, hy, hv⟩

theorem Narrow.boundary (h : Narrow F I U) (hx : x ∈ ground F) :
    ∃ y ∈ (ground F).erase x, ∀ S : ι → Finset (Finset α),
      (∀ i ∈ I, Layer (project F x) (S i)) →
      mass I U ≤ 2 * (countAt I U y + ∑ i ∈ I, cutCapacity (pairs (U i) x) (S i) y) := by
  classical
  have hex : ∀ i, ∃ K, i ∈ I → Raised (project F x) (pairs (U i) x) K := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨K, hk⟩ := raise_layer ((h.layers i hi).pairs_sub x)
      exact ⟨K, fun _ => hk⟩
    · exact ⟨∅, fun hh => (hi hh).elim⟩
  choose K hK using hex
  obtain ⟨y, hy, hv⟩ := h.split hx hK
  refine ⟨y, hy, ?_⟩
  intro S hs
  apply hv.trans
  apply Nat.mul_le_mul_left
  unfold countAt
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hle := (hK i hi).degree_cut (hs i hi) y
  have hp := project_degree (mem_erase.mp hy).1 (U i)
  have he := degree_capacity (pairs (U i) x) (S i) y
  omega

end Frankl
