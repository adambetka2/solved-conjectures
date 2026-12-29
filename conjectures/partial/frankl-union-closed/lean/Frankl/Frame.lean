module

public import Frankl.Copies

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {β : Type u} [DecidableEq β] {T U : Finset (Finset β)}

def Absorbs (F G : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, A ∪ B ∈ G

theorem Absorbs.tensor (h : Absorbs F G) (ht : Absorbs T U) :
    Absorbs (Frankl.tensor F T) (Frankl.tensor G U) := by
  intro R hR S hS
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_tensor.mp hR
  obtain ⟨C, hC, D, hD, rfl⟩ := mem_tensor.mp hS
  exact mem_tensor.mpr ⟨A ∪ C, h A hA C hC, B ∪ D, ht B hB D hD, disjSum_union A C B D⟩

theorem Absorbs.closed (h : Absorbs F G) (hf : SupClosed (↑F : Set (Finset α)))
    (hg : SupClosed (↑G : Set (Finset α))) : SupClosed (↑(F ∪ G) : Set (Finset α)) := by
  intro A hA B hB
  apply mem_union.mpr
  rcases mem_union.mp hA with ha | ha <;> rcases mem_union.mp hB with hb | hb
  · exact .inl (hf ha hb)
  · exact .inr (h _ ha _ hb)
  · exact .inr (union_comm B A ▸ h _ hb _ ha)
  · exact .inr (hg ha hb)

def frame (T : Finset (Finset β)) :=
  tensor {ground T} T ∪ tensor T {ground T}

theorem frame_card (T : Finset (Finset β)) : (frame T).card ≤ 2 * T.card := by
  apply (card_union_le _ _).trans
  simp [tensor_card, two_mul]

theorem frame_subset (ht : ground T ∈ T) : frame T ⊆ tensor T T := by
  exact union_subset (tensor_mono (singleton_subset_iff.mpr ht) (Subset.refl _))
    (tensor_mono (Subset.refl _) (singleton_subset_iff.mpr ht))

theorem frame_absorbs (ht : SupClosed (↑T : Set (Finset β))) :
    Absorbs (tensor T T) (frame T) := by
  intro R hR S hS
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_tensor.mp hR
  rcases mem_union.mp hS with hleft | hright
  · obtain ⟨C, hC, D, hD, rfl⟩ := mem_tensor.mp hleft
    obtain rfl := mem_singleton.mp hC
    rw [disjSum_union, union_eq_right.mpr (subset_top hA)]
    exact mem_union_left _ (mem_tensor.mpr ⟨_, mem_singleton_self _, _, ht hB hD, rfl⟩)
  · obtain ⟨C, hC, D, hD, rfl⟩ := mem_tensor.mp hright
    obtain rfl := mem_singleton.mp hD
    rw [disjSum_union, union_eq_right.mpr (subset_top hB)]
    exact mem_union_right _ (mem_tensor.mpr ⟨_, ht hA hC, _, mem_singleton_self _, rfl⟩)

def poles (T : Finset (Finset β)) : Finset (Finset (β ⊕ β)) :=
  {(ground T).disjSum ∅, (∅ : Finset β).disjSum (ground T)}

theorem poles_subset (he : ∅ ∈ T) : poles T ⊆ frame T := by
  intro R hR
  rcases mem_insert.mp hR with rfl | h
  · exact mem_union_left _ (mem_tensor.mpr ⟨_, mem_singleton_self _, _, he, rfl⟩)
  · obtain rfl := mem_singleton.mp h
    exact mem_union_right _ (mem_tensor.mpr ⟨_, he, _, mem_singleton_self _, rfl⟩)

theorem poles_ne (hn : (ground T).Nonempty) :
    (ground T).disjSum (∅ : Finset β) ≠ (∅ : Finset β).disjSum (ground T) := by
  intro he
  obtain ⟨x, hx⟩ := hn
  have ha : Sum.inl x ∈ (ground T).disjSum (∅ : Finset β) := inl_mem_disjSum.mpr hx
  rw [he] at ha
  exact notMem_empty x (inl_mem_disjSum.mp ha)

theorem poles_card (hn : (ground T).Nonempty) : (poles T).card = 2 := card_pair (poles_ne hn)

theorem poles_half (hn : (ground T).Nonempty) :
    HalfOn (poles T) ((ground T).disjSum (ground T)) := by
  rintro (x | x) hx <;> rw [poles_card hn, degree] <;> simp only [inl_mem_disjSum,
    inr_mem_disjSum] at hx <;> simp only [poles, filter_insert, filter_singleton,
    inl_mem_disjSum, inr_mem_disjSum, hx, notMem_empty, ite_true, ite_false, card_singleton,
    insert_empty_eq, Nat.mul_one]

def framed (F G : Finset (Finset α)) (T : Finset (Finset β)) :=
  tensor F (tensor T T) ∪ tensor G (frame T)

theorem framed_closed (hf : SupClosed (↑F : Set (Finset α)))
    (hg : SupClosed (↑G : Set (Finset α))) (h : F ⊆ G)
    (ht : SupClosed (↑T : Set (Finset β))) (hn : T.Nonempty) :
    SupClosed (↑(framed F G T) : Set (Finset (α ⊕ (β ⊕ β)))) := by
  have hab : Absorbs F G := fun _ hA _ hB => hg (h hA) hB
  have hu : SupClosed (↑(frame T) : Set (Finset (β ⊕ β))) :=
    fun _ hA _ hB => frame_absorbs ht _ (frame_subset (top_row ht hn) hA) _ hB
  exact (hab.tensor (frame_absorbs ht)).closed (tensor_closed hf (tensor_closed ht ht))
    (tensor_closed hg hu)

theorem tensor_ground (F : Finset (Finset α)) (T : Finset (Finset β)) :
    ground (tensor F T) ⊆ (ground F).disjSum (ground T) := by
  intro x hx
  obtain ⟨R, hR, hxr⟩ := mem_ground.mp hx
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_tensor.mp hR
  exact disjSum_mono (subset_top hA) (subset_top hB) hxr

theorem framed_half {B : Finset (Finset α)} (h : F ⊆ G)
    (hb : HalfOn B (ground G)) (ht : ground T ∈ T) (hn : (ground T).Nonempty) :
    HalfOn (tensor B (poles T)) (ground (framed F G T)) := by
  have hs : framed F G T ⊆ tensor G (tensor T T) :=
    union_subset (tensor_mono h (Subset.refl _)) (tensor_mono (Subset.refl _) (frame_subset ht))
  intro x hx
  exact (hb.tensor (poles_half hn)) x
    (disjSum_mono (Subset.refl _) (tensor_ground T T)
      (tensor_ground G (tensor T T) (ground_mono hs hx)))

end Frankl
