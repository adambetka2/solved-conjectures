module

public import Frankl.PrivatePoints

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def PairedTraces (G U : Finset (Finset α)) (A W : Finset α) : Prop :=
  ∀ B ⊆ W, B.Nonempty →
    ∃ L ∈ G, ∃ R ∈ U, A ⊆ L ∧ L ⊆ R ∧ W ∩ L = B ∧ W ∩ R = B

theorem EqualSections.paired (s : EqualSections F G U) (hp : PrivatePoints U W)
    (hq : PrivatePoints (G.filter fun C => A ⊂ C) W) : PairedTraces G U A W := by
  have hc : SupClosed (↑(G.filter fun C => A ⊂ C) : Set (Finset α)) := by
    intro L hl M hm
    obtain ⟨hl, hs⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨s.base hl (mem_filter.mp hm).1,
      Finset.ssubset_of_ssubset_of_subset hs subset_union_left⟩
  intro B hb hn
  obtain ⟨L, hl, he⟩ := hq.trace hc hb hn
  obtain ⟨R, hr, ht⟩ := hp.trace s.upper hb hn
  obtain ⟨hl, hsub⟩ := mem_filter.mp hl
  exact ⟨L, hl, R ∪ L, s.absorb _ hr _ hl, hsub.1, subset_union_right, he,
    by rw [inter_union_distrib_left, ht, he, union_self]⟩

theorem EqualSections.hit_size (s : EqualSections F G U) (h : Tight F)
    (hw : W ⊆ ground G) (hh : Hits U W) : 2 ≤ W.card := by
  obtain ⟨R, hr⟩ := (s.used h.nonempty).2
  obtain ⟨x, hx⟩ := hh _ hr
  have hxw := (mem_inter.mp hx).1
  by_contra! hle
  have hu : degree U x = U.card := by
    rw [degree, filter_true_of_mem]
    intro A ha
    obtain ⟨y, hy⟩ := hh _ ha
    have he := card_le_one_iff.mp (Nat.le_of_lt_succ hle) (mem_inter.mp hy).1 hxw
    exact he ▸ (mem_inter.mp hy).2
  have := s.counts x
  have := degree_pos.mpr (hw hxw)
  have := s.equal
  have := s.total
  have := h.small x
  omega

theorem EqualSections.witness (s : EqualSections F G U) (h : Tight F)
    (ha : A ∈ growthRows G U) :
    ∃ W ⊆ ground G \ A, 2 ≤ W.card ∧ Hits U W ∧ PairedTraces G U A W := by
  obtain ⟨W, hw, ht, hp, hq⟩ := (mem_growthRows.mp ha).2.private_hits
  exact ⟨W, hw, s.hit_size h (hw.trans sdiff_subset) ht, ht, s.paired hp hq⟩

theorem MinimalTight.traces (h : MinimalTight F) (s : EqualSections F G U) :
    ∃ i ∈ ground G, ∃ A ∈ G, i ∈ A ∧ G.card < 2 * degree G i ∧
      ∃ W ⊆ ground G \ A, 2 ≤ W.card ∧ Hits U W ∧ PairedTraces G U A W := by
  obtain ⟨i, hi, he, hh⟩ := h.growth s
  obtain ⟨A, ha, hx⟩ := mem_ground.mp (degree_pos.mp
    (show 0 < degree (growthRows G U) i by omega))
  exact ⟨i, hi, A, (mem_growthRows.mp ha).1, hx, he, s.witness h.toTight ha⟩

end Frankl
