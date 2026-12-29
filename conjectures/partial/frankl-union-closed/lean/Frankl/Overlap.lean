module

public import Frankl.Retention

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open scoped Classical

def Overlap (F : Finset (Finset α)) (W L : Finset α) : Prop :=
  ∃ M ∈ F, ∃ R ∈ F, L ⊂ M ∧ M ⊆ R ∧ M ∩ W = L ∩ W ∧ FirstLift F W (R ∩ W) L R ∧
    ∀ x ∈ M \ L, x ∉ W ∧ ∃ z ∈ (R ∩ W) \ (L ∩ W), ImpliesAt F R z x ∧ StrictArrow F z x

noncomputable def retainedRows (F U : Finset (Finset α)) (W : Finset α) :=
  U.filter fun L => ¬ Overlap F W L

theorem Layer.retention (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (W : Finset α) : dominated F (retainedRows F U W) U W := by
  intro A _ B hb hab
  by_contra hle
  have hd : (lifts U W B).card < (lifts (retainedRows F U W) W A).card := lt_of_not_ge hle
  obtain ⟨L, hl, M, hm, R, hr, hlm, hmr, ht, hs⟩ :=
    lift_drop h hc hb hab (filter_subset _ _) hd
  obtain ⟨hl, he⟩ := mem_lifts.mp hl
  obtain ⟨hm, hm'⟩ := mem_lifts.mp hm
  obtain ⟨hr, hr'⟩ := mem_lifts.mp hr
  apply (mem_filter.mp hl).2
  exact ⟨M, h.sub hm, R, h.sub hr, hlm, hmr, hm'.trans he.symm, by rwa [hr'], by rwa [hr', he]⟩

theorem Overlap.arrow (h : Overlap F W L) :
    ∃ z ∈ W, ∃ x ∈ ground F \ W, z ∉ L ∧ x ∉ L ∧ StrictArrow F z x := by
  obtain ⟨M, hm, R, _, hlm, _, _, _, hh⟩ := h
  obtain ⟨x, hxm, hxl⟩ := exists_of_ssubset hlm
  obtain ⟨hn, z, hz, _, ha⟩ := hh x (mem_sdiff.mpr ⟨hxm, hxl⟩)
  obtain ⟨hzr, hzl⟩ := mem_sdiff.mp hz
  have hw := (mem_inter.mp hzr).2
  exact ⟨z, hw, x, mem_sdiff.mpr ⟨mem_subset_ground hm hxm, hn⟩,
    fun h => hzl (mem_inter.mpr ⟨h, hw⟩), hxl, ha⟩

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

noncomputable def overlapCount (F : Finset (Finset α)) (I : Finset ι)
    (V : ι → Finset (Finset α)) (W : Finset α) (y : α) :=
  ∑ i ∈ I, ((V i).filter fun L => y ∉ L ∧ Overlap F W L).card

theorem overlap_partition (F : Finset (Finset α)) (I : Finset ι)
    (V : ι → Finset (Finset α)) (W : Finset α) (y : α) :
    mass I V + countAt I (fun i => retainedRows F (V i) W) y =
      mass I (fun i => retainedRows F (V i) W) + countAt I V y + overlapCount F I V W y := by
  unfold mass countAt overlapCount
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hh := card_filter_add_card_filter_not (s := V i) (fun L => y ∈ L)
  have hk := card_filter_add_card_filter_not (s := retainedRows F (V i) W) (fun L => y ∈ L)
  have hp := card_filter_add_card_filter_not (s := (V i).filter fun L => y ∉ L)
    (Overlap F W)
  have he : (retainedRows F (V i) W).filter (fun L => y ∉ L) =
      ((V i).filter fun L => y ∉ L).filter (fun L => ¬ Overlap F W L) := by
    ext L
    simp [retainedRows, and_left_comm, and_comm]
  rw [he] at hk
  rw [← filter_filter]
  dsimp only [degree]
  omega

theorem TraceMinimal.overlaps (h : TraceMinimal F I V) (hne : W.Nonempty)
    (hw : W ⊂ ground F) :
    ∃ y ∈ W, mass I V ≤ 2 * countAt I V y + overlapCount F I V W y := by
  obtain ⟨y, hy, hv⟩ := h.retained hne hw
  have := hv (fun i => retainedRows F (V i) W) (fun _ _ => filter_subset _ _)
    (fun i hi => (h.layers i hi).retention h.closed W)
  have := overlap_partition F I V W y
  exact ⟨y, hy, by omega⟩

theorem TraceMinimal.crossing (h : TraceMinimal F I V) (hne : W.Nonempty)
    (hw : W ⊂ ground F) :
    ∃ z ∈ W, ∃ x ∈ ground F \ W, StrictArrow F z x := by
  obtain ⟨y, _, hv⟩ := h.overlaps hne hw
  have hp : 0 < overlapCount F I V W y := by have := h.small y; omega
  unfold overlapCount at hp
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨L, hl⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
  obtain ⟨z, hz, x, hx, _, _, ha⟩ := (mem_filter.mp hl).2.2.arrow
  exact ⟨z, hz, x, hx, ha⟩

end Frankl
