module

public import Frankl.MinimalTrace

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def persistent (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :=
  (traces F W).filter fun A => ∀ B ∈ traces F W, A ⊆ B → t < (lifts U W B).card

theorem persistent_layer (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :
    Layer (traces F W) (persistent F U W t) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro A B ha hb hab
  exact mem_filter.mpr ⟨hb, fun C hc hbc => (mem_filter.mp ha).2 _ hc (hab.trans hbc)⟩

theorem persistent_sub (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :
    persistent F U W t ⊆ level F U W t := by
  intro A ha
  obtain ⟨ha, hm⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, hm _ ha Subset.rfl⟩

def dominated (F G U : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ A ∈ traces F W, ∀ B ∈ traces F W, A ⊆ B → (lifts G W A).card ≤ (lifts U W B).card

theorem dominated.sub (hd : dominated F G U W) (t : ℕ) :
    level F G W t ⊆ persistent F U W t := by
  intro A ha
  obtain ⟨ha, hh⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, fun B hb hab => lt_of_lt_of_le hh (hd A ha B hb hab)⟩

variable {ι : Type u} {I : Finset ι} {V K : ι → Finset (Finset α)}

theorem layer_omissions (h : ∀ i ∈ I, K i ⊆ V i) (x : α) :
    mass I K + countAt I V x ≤ mass I V + countAt I K x := by
  unfold mass countAt
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hh := degree_partition (h i hi) x
  have := card_sdiff_add_card_eq_card (h i hi)
  have he : degree (V i \ K i) x ≤ (V i \ K i).card := card_filter_le _ _
  omega

theorem TraceMinimal.retained (h : TraceMinimal F I V) (hne : W.Nonempty)
    (hw : W ⊂ ground F) :
    ∃ y ∈ W, ∀ K : ι → Finset (Finset α), (∀ i ∈ I, K i ⊆ V i) →
      (∀ i ∈ I, dominated F (K i) (V i) W) →
      mass I K ≤ countAt I K y + countAt I V y := by
  let J := I ×ˢ range F.card
  let S := fun j : ι × ℕ => persistent F (V j.1) W j.2
  obtain ⟨y, hy, hv⟩ := h.frequent hne hw J S (fun _ _ => persistent_layer _ _ _ _)
  have hh : ∀ j ∈ J, S j ⊆ tower F V W j := fun _ _ => persistent_sub _ _ _ _
  have hs : countAt J S y ≤ countAt J (tower F V W) y :=
    sum_le_sum fun j hj => degree_mono (hh j hj) y
  have hu : ∀ i ∈ I, V i ⊆ F := fun i hi => (h.layers i hi).sub
  have he : countAt J (tower F V W) y = countAt I V y := tower_count hu hy
  refine ⟨y, hy, ?_⟩
  intro K hk hd
  have hks : ∀ j ∈ J, tower F K W j ⊆ S j := fun j hj =>
    (hd j.1 (mem_product.mp hj).1).sub j.2
  have hku : ∀ i ∈ I, K i ⊆ F := fun i hi => (hk i hi).trans (hu i hi)
  have hm : mass J (tower F K W) = mass I K := tower_mass hku W
  have hc : countAt J (tower F K W) y = countAt I K y := tower_count hku hy
  have := layer_omissions hks y
  omega

end Frankl
