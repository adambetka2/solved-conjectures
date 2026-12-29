module

public import Frankl.Overlap

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

theorem Layer.two (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (ha : ({x, y} : Finset α) ∈ F) : U.card ≤ degree U x + degree U y := by
  let X := U.filter fun A => x ∈ A
  let Y := U.filter fun A => y ∈ A
  let D := U \ (X ∪ Y)
  let f := fun A : Finset α => A ∪ {x, y}
  have hf : Set.MapsTo f ↑D ↑(X ∩ Y) := by
    intro L hl
    have hu := (mem_sdiff.mp hl).1
    have hh : f L ∈ U := h.upper hu (hc (h.sub hu) ha) subset_union_left
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hh, by simp [f]⟩, mem_filter.mpr ⟨hh, by simp [f]⟩⟩
  have inv : ∀ L ∈ D, f L \ {x, y} = L := by
    intro L hl
    obtain ⟨hlu, hn⟩ := mem_sdiff.mp hl
    have hx : x ∉ L := fun hx => hn (mem_union_left _ (mem_filter.mpr ⟨hlu, hx⟩))
    have hy : y ∉ L := fun hy => hn (mem_union_right _ (mem_filter.mpr ⟨hlu, hy⟩))
    ext z
    by_cases hzx : z = x
    · simp [hzx, hx]
    by_cases hzy : z = y
    · simp [hzy, hy]
    simp [f, hzx, hzy]
  have hinj : Set.InjOn f ↑D := by
    intro L hl M hm he
    simpa only [inv L hl, inv M hm] using congrArg (fun T => T \ {x, y}) he
  have hd : D.card ≤ (X ∩ Y).card := card_le_card_of_injOn f hf hinj
  have he : D.card + (X ∪ Y).card = U.card :=
    card_sdiff_add_card_eq_card (union_subset (filter_subset _ _) (filter_subset _ _))
  change U.card ≤ X.card + Y.card
  have := card_union_add_card_inter X Y
  omega

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

theorem Layered.three (h : Layered F I V) (ha : A ∈ F) (hn : A.Nonempty) :
    3 ≤ A.card := by
  have hh : ∀ x y, ({x, y} : Finset α) ∉ F := by
    intro x y he
    have hm : mass I V ≤ countAt I V x + countAt I V y := by
      unfold mass countAt
      rw [← sum_add_distrib]
      exact sum_le_sum fun i hi => (h.layers i hi).two h.closed he
    have := h.small x
    have := h.small y
    omega
  by_contra ht
  have hpos := card_pos.mpr hn
  by_cases ho : A.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp ho
    exact hh x x (by simpa using ha)
  · obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
    exact hh x y ha

theorem TraceMinimal.connected (h : TraceMinimal F I V) (hz : z ∈ ground F)
    (hx : x ∈ ground F) : Relation.ReflTransGen (StrictArrow F) z x := by
  classical
  let S := (ground F).filter fun a => Relation.ReflTransGen (StrictArrow F) z a
  have hs : S.Nonempty := ⟨z, mem_filter.mpr ⟨hz, .refl⟩⟩
  by_contra hn
  have hsub : S ⊂ ground F :=
    ⟨filter_subset _ _, fun hh => hn (mem_filter.mp (hh hx)).2⟩
  obtain ⟨u, hu, v, hv, ha⟩ := h.crossing hs hsub
  obtain ⟨hv, hnv⟩ := mem_sdiff.mp hv
  exact hnv (mem_filter.mpr ⟨hv, (mem_filter.mp hu).2.tail ha⟩)

theorem Layered.obstruction (h : Layered F I V) :
    ∃ W ⊆ ground F, W.Nonempty ∧
      (∀ A ∈ F, (A ∩ W).Nonempty → 3 ≤ (A ∩ W).card) ∧
      (∀ S : Finset α, S.Nonempty → S ⊂ W →
        ∃ z ∈ S, ∃ x ∈ W \ S, StrictArrow F z x) ∧
      (∀ z ∈ W, ∀ x ∈ W, Relation.ReflTransGen (StrictArrow (traces F W)) z x) := by
  obtain ⟨W, hw, κ, J, U, hu⟩ := h.minimal_trace
  have he := traces_used F hw
  refine ⟨W, hw, he ▸ hu.used, ?_, ?_, ?_⟩
  · intro A ha hn
    exact hu.three (mem_image_of_mem (fun L => L ∩ W) ha) hn
  · intro S hs hs'
    obtain ⟨z, hz, x, hx, har⟩ := hu.crossing hs (by rwa [he])
    exact ⟨z, hz, x, by rwa [he] at hx, har.lift h.closed⟩
  · intro z hz x hx
    exact hu.connected (by rwa [he]) (by rwa [he])

end Frankl
