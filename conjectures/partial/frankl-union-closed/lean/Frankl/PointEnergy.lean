module

public import Frankl.TraceEnergy

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Refinement

variable {S T : Finset α} {D E H : Finset (Finset α)}

open Mixture

theorem piece_sum (h : Pieces F G H) (f : Finset α → ℝ) (a b : ℝ)
    (hg : ∀ A ∈ G, f A = a) (hh : ∀ A ∈ H, f A = b) :
    ∑ A ∈ F, f A = G.card * a + H.card * b := by
  rw [← h.cover, sum_union h.disjoint, sum_congr rfl hg, sum_congr rfl hh]
  simp

theorem lower_part (h : Slice F G H x) (ha : A ∈ G) : part F {x} A = G := by
  have hx : x ∉ A := fun he => h.lower (mem_subset_ground ha he)
  ext B
  rw [mem_part, inter_singleton_of_notMem hx]
  constructor
  · rintro ⟨hb, he⟩
    rw [← h.cover, mem_union] at hb
    exact hb.resolve_right fun hu => by
      rw [inter_singleton_of_mem (h.upper _ hu)] at he
      simp at he
  · intro hb
    exact ⟨(mem_blocks.mp h.left).1 hb,
      inter_singleton_of_notMem (fun he => h.lower (mem_subset_ground hb he))⟩

theorem upper_part (h : Slice F G H x) (ha : A ∈ H) : part F {x} A = H := by
  ext B
  rw [mem_part, inter_singleton_of_mem (h.upper _ ha)]
  constructor
  · rintro ⟨hb, he⟩
    rw [← h.cover, mem_union] at hb
    exact hb.resolve_left fun hl =>
      h.lower (mem_subset_ground hl (mem_inter.mp (he.symm ▸ mem_singleton_self x)).1)
  · intro hb
    exact ⟨(mem_blocks.mp h.right).1 hb, inter_singleton_of_mem (h.upper _ hb)⟩

theorem point_energy (h : Slice F G H x) : energy F {x} = kernel G H := by
  have hg := sups_id (mem_blocks.mp h.left).2.2
  have hh := sups_id (mem_blocks.mp h.right).2.2
  have hs : size F {x} = G.card * log G.card + H.card * log H.card := by
    refine piece_sum h.toPieces _ _ _ (fun A ha => ?_) (fun A ha => ?_)
    · rw [lower_part h ha]
    · rw [upper_part h ha]
  have hp (A : Finset α) :
      ∑ B ∈ F, log (part F {x} A ⊻ part F {x} B).card =
      G.card * log (part F {x} A ⊻ G).card + H.card * log (part F {x} A ⊻ H).card := by
    refine piece_sum h.toPieces _ _ _ (fun B hb => ?_) (fun B hb => ?_)
    · rw [lower_part h hb]
    · rw [upper_part h hb]
  have he : pairs F {x} =
      G.card * (G.card * log G.card + H.card * log (G ⊻ H).card) +
      H.card * (G.card * log (G ⊻ H).card + H.card * log H.card) := by
    refine piece_sum h.toPieces _ _ _ (fun A ha => ?_) (fun A ha => ?_)
    · rw [hp, lower_part h ha, hg]
    · rw [hp, upper_part h ha, hh, sups_comm H G]
  rw [energy, he, hs, ← h.add, Nat.cast_add, kernel]
  ring

theorem point_negative (hc : SupClosed (↑F : Set (Finset α))) (hx : x ∈ ground F)
    (hl : 2 * degree F x < F.card) : energy F {x} < 0 := by
  obtain ⟨G, H, h, hh⟩ := slice_exists hc hx (by omega)
  rw [point_energy h]
  have hv := h.add
  exact kernel_neg (mem_blocks.mp h.left).2.1 (mem_blocks.mp h.right).2.1 (by omega)
    ((sups_subset (mem_blocks.mp h.left).1 (Subset.rfl : H ⊆ H)).trans (h.absorbs hc).le)

theorem Deepest.negative (hw : Deepest F W) (hc : Counterexample F) :
    energy F W < 0 ∧ W.Nonempty ∧ W ⊂ ground F := by
  obtain ⟨x, hx⟩ := hc.used
  have he := (hw.minimal _ (singleton_subset_iff.mpr hx)).trans_lt
    (point_negative hc.closed hx (hc.small x))
  refine ⟨he, ne_empty_iff_nonempty.mp ?_, hw.subset, ?_⟩
  · intro h
    rw [h, energy_empty hc.closed] at he
    exact lt_irrefl _ he
  · intro h
    rw [Subset.antisymm hw.subset h, energy_full] at he
    exact lt_irrefl _ he

theorem critical (hc : Counterexample F) :
    ∃ W, Deepest F W ∧ energy F W < 0 ∧ W.Nonempty ∧ W ⊂ ground F ∧
      ∀ S ⊆ ground F, W ⊂ S →
        0 < size F W - size F S ∧ size F W - size F S ≤ pairs F W - pairs F S ∧
        pairs F W - pairs F S < F.card * (size F W - size F S) := by
  obtain ⟨W, hw⟩ := deepest_exists F
  obtain ⟨he, hn, hs⟩ := hw.negative hc
  exact ⟨W, hw, he, hn, hs, fun _ hg h => hw.compare hc.closed h hg⟩

end Refinement

end Frankl
