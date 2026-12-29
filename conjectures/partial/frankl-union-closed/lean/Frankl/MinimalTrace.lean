module

public import Frankl.Collision

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

theorem traces_traces (F : Finset (Finset α)) (h : A ⊆ W) :
    traces (traces F W) A = traces F A := by
  unfold traces
  rw [image_image]
  simp only [Function.comp_def, inter_assoc, inter_eq_right.mpr h]

theorem traces_self (F : Finset (Finset α)) : traces F (ground F) = F := by
  apply Subset.antisymm
  · intro A ha
    obtain ⟨R, hr, rfl⟩ := mem_image.mp ha
    rwa [inter_eq_left.mpr (fun _ hx => mem_subset_ground hr hx)]
  · intro A ha
    exact mem_image.mpr ⟨A, ha, inter_eq_left.mpr (fun _ hx => mem_subset_ground ha hx)⟩

theorem traces_used (F : Finset (Finset α)) (hw : W ⊆ ground F) :
    ground (traces F W) = W := (traces_ground F W).trans (inter_eq_right.mpr hw)

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

structure TraceMinimal (F : Finset (Finset α)) (I : Finset ι) (V : ι → Finset (Finset α)) : Prop
    extends Layered F I V where
  smaller : ∀ W, W ⊂ ground F → ∀ {κ : Type u} (J : Finset κ)
    (U : κ → Finset (Finset α)), ¬ Layered (traces F W) J U

theorem Narrow.traceMinimal (h : Narrow F I V) : TraceMinimal F I V := by
  refine ⟨h.toLayered, ?_⟩
  intro W hw κ J U hu
  have hh := h.width _ J U hu
  rw [traces_used _ hw.1] at hh
  exact (card_lt_card hw).not_ge hh

theorem Layered.minimal_trace (h : Layered F I V) :
    ∃ W ⊆ ground F, ∃ (κ : Type u) (J : Finset κ) (U : κ → Finset (Finset α)),
      TraceMinimal (traces F W) J U := by
  classical
  let L := (ground F).powerset.filter fun W => ∃ (κ : Type u) (J : Finset κ)
    (U : κ → Finset (Finset α)), Layered (traces F W) J U
  have hn : L.Nonempty :=
    ⟨ground F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ι, I, V, by rwa [traces_self]⟩⟩
  obtain ⟨W, hw, hm⟩ := L.exists_min_image card hn
  obtain ⟨hws, κ, J, U, hu⟩ := mem_filter.mp hw
  have hsub := mem_powerset.mp hws
  refine ⟨W, hsub, κ, J, U, hu, ?_⟩
  intro S hs η K M hk
  rw [traces_used F hsub] at hs
  rw [traces_traces F hs.1] at hk
  exact (card_lt_card hs).not_ge (hm S
    (mem_filter.mpr ⟨mem_powerset.mpr (hs.1.trans hsub), η, K, M, hk⟩))

theorem TraceMinimal.frequent (h : TraceMinimal F I V) (hne : W.Nonempty) (hw : W ⊂ ground F)
    {κ : Type u} (J : Finset κ) (U : κ → Finset (Finset α))
    (hu : ∀ j ∈ J, Layer (traces F W) (U j)) :
    ∃ y ∈ W, mass J U ≤ 2 * countAt J U y := by
  by_contra hn
  have he := traces_used F hw.1
  refine h.smaller W hw J U ⟨traces_closed h.closed W, he.symm ▸ hne, hu, ?_⟩
  intro y
  by_cases hy : y ∈ W
  · exact lt_of_not_ge fun hle => hn ⟨y, hy, hle⟩
  obtain ⟨z, hz⟩ := hne
  have h0 : countAt J U y = 0 := by
    apply sum_eq_zero
    intro j hj
    exact Nat.eq_zero_of_not_pos fun hpos => hy (he ▸ ground_mono (hu j hj).sub (degree_pos.mp hpos))
  have hz' : 2 * countAt J U z < mass J U := lt_of_not_ge fun hle => hn ⟨z, hz, hle⟩
  omega

end Frankl
