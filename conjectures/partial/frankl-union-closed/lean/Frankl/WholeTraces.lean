module

public import Frankl.WholeDefect

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

variable {A : Finset α}

theorem Defect.traces (h : Defect F G U) (hp : EqualPair F G)
    (ha : A ∈ U) (hm : ∀ B ∈ U, B ⊆ A → A ⊆ B) :
    ∃ W ⊆ ground U \ A, 2 ≤ W.card ∧ Hits G W ∧
      PairedTraces U (U ⊻ G) A W := by
  obtain ⟨W,hw,ht,hg,hu⟩ := (h.growth hp.first ha hm).private_hits
  refine ⟨W,hw,?_,ht,?_⟩
  · obtain ⟨B,hb⟩ := hp.right
    obtain ⟨x,hx⟩ := ht B hb
    have hxw := (mem_inter.mp hx).1
    have hxf := ground_mono h.sub (mem_sdiff.mp (hw hxw)).1
    by_contra! hle
    have he : degree G x = G.card := by
      rw [degree,filter_true_of_mem]
      intro R hr
      obtain ⟨y,hy⟩ := ht R hr
      have hyx := card_le_one_iff.mp (Nat.le_of_lt_succ hle) (mem_inter.mp hy).1 hxw
      exact hyx ▸ (mem_inter.mp hy).2
    have := hp.equal x (mem_union_left _ hxf)
    have := degree_pos.mpr hxf
    have := hp.size
    omega
  · have hc : SupClosed (↑(U.filter fun X => A ⊂ X) : Set (Finset α)) := by
      intro L hl M hm
      obtain ⟨hl,hs⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨h.closed hp.first hl (mem_filter.mp hm).1,
        Finset.ssubset_of_ssubset_of_subset hs subset_union_left⟩
    intro B hb hn
    obtain ⟨L,hl,he⟩ := hu.trace hc hb hn
    obtain ⟨R,hr,hR⟩ := hg.trace hp.second hb hn
    obtain ⟨hl,hs⟩ := mem_filter.mp hl
    exact ⟨L,hl,L ∪ R,sup_mem_sups hl hr,hs.1,subset_union_left,he,
      by rw [inter_union_distrib_left,he,hR,union_self]⟩

theorem simultaneous (hp : EqualPair F G) (hg : 2 * (F ⊻ G).card < F.card) :
    (∃ U, Defect F G U) ∧ (∃ V, Defect G F V) := by
  have hh {D E : Finset (Finset α)} (hc : SupClosed (↑D : Set (Finset α)))
      (he : 2 * (D ⊻ E).card < D.card) : ∃ U, Defect D E U := by
    apply (failure_iff hc).mp
    intro h
    have ht := h.matching.cuts _ (Subset.refl D)
    rw [layer_sups hc (layer_self D)] at ht
    omega
  exact ⟨hh hp.first hg,hh hp.second (by rw [sups_comm,← hp.size];exact hg)⟩

theorem sufficient (h : ∀ (β : Type u) [DecidableEq β] (D E : Finset (Finset β)),
    EqualPair D E → ∀ U V, Defect D E U → Defect E D V → False) : Conjecture.{u} := by
  rw [conjecture_iff_bit]
  intro β inst D E hp
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  by_contra! hn
  obtain ⟨⟨U,hu⟩,V,hv⟩ := simultaneous hp (by omega)
  exact h β D E hp U V hu hv

end Whole

end Frankl
