module

public import Frankl.Layers

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def traces (F : Finset (Finset α)) (W : Finset α) :=
  F.image fun R => R ∩ W

def lifts (U : Finset (Finset α)) (W A : Finset α) :=
  U.filter fun R => R ∩ W = A

def level (F U : Finset (Finset α)) (W : Finset α) (t : ℕ) :=
  (traces F W).filter fun A => t < (lifts U W A).card

@[simp] theorem mem_lifts : R ∈ lifts U W A ↔ R ∈ U ∧ R ∩ W = A :=
  mem_filter

theorem traces_closed (hc : SupClosed (↑F : Set (Finset α))) (W : Finset α) :
    SupClosed (↑(traces F W) : Set (Finset α)) := by
  intro A ha B hb
  obtain ⟨L, hl, rfl⟩ := mem_image.mp ha
  obtain ⟨M, hm, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨L ∪ M, hc hl hm, union_inter_distrib_right _ _ _⟩

theorem traces_ground (F : Finset (Finset α)) (W : Finset α) :
    ground (traces F W) = ground F ∩ W := by
  ext x
  rw [mem_inter, mem_ground, mem_ground]
  constructor
  · rintro ⟨A, ha, hx⟩
    obtain ⟨R, hr, rfl⟩ := mem_image.mp ha
    exact ⟨⟨R, hr, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
  · rintro ⟨⟨R, hr, hx⟩, hw⟩
    exact ⟨R ∩ W, mem_image_of_mem (fun A => A ∩ W) hr, mem_inter.mpr ⟨hx, hw⟩⟩

theorem trace_sub (ha : A ∈ traces F W) : A ⊆ W := by
  obtain ⟨R, _, rfl⟩ := mem_image.mp ha
  exact inter_subset_right

theorem levels_filter (hu : U ⊆ F) (W : Finset α) (p : Finset α → Prop) [DecidablePred p] :
    (∑ t ∈ range F.card, ((level F U W t).filter p).card) =
      (U.filter fun R => p (R ∩ W)).card := by
  have he : Set.MapsTo (fun R : Finset α => R ∩ W) ↑(U.filter fun R => p (R ∩ W))
      ↑((traces F W).filter p) := by
    intro R hr
    obtain ⟨hru, hpr⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_image_of_mem (fun A => A ∩ W) (hu hru), hpr⟩
  rw [card_eq_sum_card_fiberwise he]
  have hv : ∀ t, ((level F U W t).filter p).card =
      ∑ A ∈ (traces F W).filter p, if t < (lifts U W A).card then 1 else 0 := by
    intro t
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext A
    simp [level, and_left_comm, and_comm]
  simp_rw [hv]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  have hp := (mem_filter.mp ha).2
  have hle : (lifts U W A).card ≤ F.card :=
    card_le_card ((filter_subset _ _).trans hu)
  have ht : (range F.card).filter (fun t => t < (lifts U W A).card) =
      range (lifts U W A).card := by
    ext t
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hle, h⟩⟩
  rw [sum_boole, Nat.cast_id, ht, card_range]
  congr 1
  ext R
  simp only [mem_lifts, mem_filter]
  exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ hp⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

def tower (F : Finset (Finset α)) (V : ι → Finset (Finset α)) (W : Finset α) (j : ι × ℕ) :=
  level F (V j.1) W j.2

theorem tower_mass (hv : ∀ i ∈ I, V i ⊆ F) (W : Finset α) :
    mass (I ×ˢ range F.card) (tower F V W) = mass I V := by
  unfold mass
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  simpa [tower] using levels_filter (hv i hi) W (fun _ => True)

theorem tower_count (hv : ∀ i ∈ I, V i ⊆ F) (hx : x ∈ W) :
    countAt (I ×ˢ range F.card) (tower F V W) x = countAt I V x := by
  unfold countAt degree
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  simpa [tower, hx] using levels_filter (hv i hi) W (fun A => x ∈ A)

end Frankl
