module

public import Frankl.GrowthRows

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def Hits (F : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ A ∈ F, (W ∩ A).Nonempty

def PrivatePoints (F : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ i ∈ W, ∃ A ∈ F, W ∩ A = {i}

theorem Hits.private_subset (h : Hits F W) :
    ∃ B ⊆ W, Hits F B ∧ PrivatePoints F B := by
  classical
  let S := W.powerset.filter (Hits F)
  obtain ⟨B, hb, hm⟩ := S.exists_min_image card
    ⟨W, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨hb, he⟩ := mem_filter.mp hb
  refine ⟨B, mem_powerset.mp hb, he, ?_⟩
  intro i hi
  have hn : ¬ Hits F (B.erase i) := by
    intro ht
    exact (card_erase_lt_of_mem hi).not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset i B).trans (mem_powerset.mp hb)), ht⟩))
  unfold Hits at hn
  push Not at hn
  obtain ⟨A, ha, hn⟩ := hn
  have hx : ∀ j ∈ B ∩ A, j = i := by
    intro j hj
    obtain ⟨hb, hy⟩ := mem_inter.mp hj
    by_contra hji
    exact (not_nonempty_iff_eq_empty.mpr hn) ⟨j, mem_inter.mpr ⟨mem_erase.mpr ⟨hji, hb⟩, hy⟩⟩
  obtain ⟨j, hj⟩ := he A ha
  exact ⟨A, ha, Subset.antisymm (fun k hk => mem_singleton.mpr (hx k hk))
    (singleton_subset_iff.mpr (hx _ hj ▸ hj))⟩

theorem PrivatePoints.restrict (h : PrivatePoints F W) (hs : B ⊆ W) :
    PrivatePoints F B := by
  intro i hi
  obtain ⟨A, ha, he⟩ := h i (hs hi)
  refine ⟨A, ha, Subset.antisymm (he ▸ inter_subset_inter hs (Subset.rfl : A ⊆ A)) ?_⟩
  have hm : i ∈ W ∩ A := he ▸ mem_singleton_self _
  exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hi, (mem_inter.mp hm).2⟩)

theorem PrivatePoints.trace (h : PrivatePoints F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hs : B ⊆ W) (hn : B.Nonempty) : ∃ A ∈ F, W ∩ A = B := by
  induction B using Finset.induction_on with
  | empty => simp at hn
  | @insert i B _ ih =>
    obtain ⟨hi, hb⟩ := insert_subset_iff.mp hs
    obtain ⟨A, ha, hx⟩ := h i hi
    rcases B.eq_empty_or_nonempty with rfl | hn
    · exact ⟨A, ha, hx⟩
    obtain ⟨R, hr, hy⟩ := ih hb hn
    exact ⟨A ∪ R, hc ha hr, by rw [inter_union_distrib_left, hx, hy, singleton_union]⟩

theorem ForcesGrowth.private_hits (h : ForcesGrowth G U A) :
    ∃ B ⊆ ground G \ A, Hits U B ∧ PrivatePoints U B ∧
      PrivatePoints (G.filter fun C => A ⊂ C) B := by
  let H := G.filter fun C => A ⊂ C
  have hh : Hits H (ground G \ A) := by
    intro C hc
    obtain ⟨hc, hs⟩ := mem_filter.mp hc
    obtain ⟨i, hi, ha⟩ := not_subset.mp hs.2
    exact ⟨i, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_subset_ground hc hi, ha⟩, hi⟩⟩
  obtain ⟨S, hs, hv, hp⟩ := hh.private_subset
  have hu : Hits U S := by
    intro R hr
    obtain ⟨C, hc, hh, he⟩ := h R hr
    obtain ⟨i, hi⟩ := hv C (mem_filter.mpr ⟨hc, hh⟩)
    obtain ⟨hi, hx⟩ := mem_inter.mp hi
    exact ⟨i, mem_inter.mpr ⟨hi, (mem_union.mp (he hx)).resolve_left (mem_sdiff.mp (hs hi)).2⟩⟩
  obtain ⟨B, hb, ht, hq⟩ := hu.private_subset
  exact ⟨B, hb.trans hs, ht, hq, hp.restrict hb⟩

end Frankl
