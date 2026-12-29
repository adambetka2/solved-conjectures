module

public import Frankl.Relocation

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {J V : Finset (Finset α)} {B : Finset α} {g : Finset α → Finset α}

theorem Layer.destination (h : Layer F V) (hc : SupClosed (↑F : Set (Finset α)))
    (ha : A ∈ pairs V x) (hb : B ∈ project F x) (hab : A ⊆ B) (hn : B ∉ pairs V x) :
    B ∉ F ∧ x ∉ B ∧ insert x B ∈ V ∧
    ∃ C ∈ pairs V x, A ⊆ C ∧ C ⊂ B ∧ ∀ D ∈ F, D ⊆ B → D ⊆ C := by
  obtain ⟨hA, _, hAx⟩ := mem_pairs.mp ha
  have hxB : x ∉ B := by
    obtain ⟨Z, _, rfl⟩ := mem_image.mp hb
    exact notMem_erase _ _
  have hb' : B ∉ F := by
    intro hbf
    apply hn
    refine mem_pairs.mpr ⟨h.upper hA hbf hab, hxB, ?_⟩
    have hu : insert x A ∪ B ∈ F := hc (h.sub hAx) hbf
    rw [insert_union, union_eq_right.mpr hab] at hu
    exact h.upper hAx hu (insert_subset_insert x hab)
  have hbx : insert x B ∈ V := by
    refine h.upper hAx ?_ (insert_subset_insert x hab)
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hb
    by_cases hz : x ∈ Z
    · rwa [insert_erase hz]
    · rw [erase_eq_of_notMem hz] at hb'
      exact (hb' hZ).elim
  refine ⟨hb', hxB, hbx, ?_⟩
  let L := F.filter (· ⊆ B)
  obtain ⟨C, hC, hmax⟩ := L.exists_max_image card ⟨A, mem_filter.mpr ⟨h.sub hA, hab⟩⟩
  obtain ⟨hCF, hCB⟩ := mem_filter.mp hC
  have hl : ∀ D ∈ F, D ⊆ B → D ⊆ C := by
    intro D hd hdb
    have he : D ∪ C = C := (eq_of_subset_of_card_le subset_union_right (hmax _
      (mem_filter.mpr ⟨hc hd hCF, union_subset hdb hCB⟩))).symm
    exact union_eq_right.mp he
  have hac := hl A (h.sub hA) hab
  have hxC : insert x C ∈ F := by
    have hu : insert x A ∪ C ∈ F := hc (h.sub hAx) hCF
    rwa [insert_union, union_eq_right.mpr hac] at hu
  exact ⟨C, mem_pairs.mpr ⟨h.upper hA hCF hac, fun hh => hxB (hCB hh),
    h.upper hAx hxC (insert_subset_insert x hac)⟩, hac,
    ⟨hCB, fun hbc => hb' ((Subset.antisymm hCB hbc) ▸ hCF)⟩, hl⟩

theorem Relocation.forcing (h : Relocation (pairs V x) J g) (hj : Layer (project F x) J)
    (hv : Layer F V) (hc : SupClosed (↑F : Set (Finset α))) (ha : A ∈ pairs V x \ J) :
    g A ∉ F ∧ insert x (g A) ∈ V ∧
    ∃ z ∈ g A, z ∉ A ∧ ∀ D ∈ F, D ⊆ insert x (g A) → z ∈ D → x ∈ D := by
  have hb : g A ∈ J \ pairs V x := h.onto ▸ mem_image_of_mem g ha
  obtain ⟨hbJ, hbP⟩ := mem_sdiff.mp hb
  obtain ⟨hbf, _, hbx, C, _, hac, hcb, hl⟩ := hv.destination hc
    (mem_sdiff.mp ha).1 (hj.sub hbJ) (h.up A ha) hbP
  obtain ⟨z, hz, hzc⟩ := exists_of_ssubset hcb
  refine ⟨hbf, hbx, z, hz, fun hzA => hzc (hac hzA), ?_⟩
  intro D hd hdb hzd
  by_contra hn
  exact hzc (hl D hd (fun t ht => (mem_insert.mp (hdb ht)).resolve_left
    (fun he => hn (he ▸ ht))) hzd)

variable {ι : Type u} {I : Finset ι} {U K : ι → Finset (Finset α)}

theorem Narrow.transfer (h : Narrow F I U) (hx : x ∈ ground F)
    (hK : ∀ i ∈ I, Raised (project F x) (pairs (U i) x) (K i))
    (f : ι → Finset α → Finset α)
    (hf : ∀ i ∈ I, Relocation (pairs (U i) x) (K i) (f i)) :
    ∃ y ∈ (ground F).erase x,
      mass I U ≤ 2 * (countAt I U y + ∑ i ∈ I, (crosses (pairs (U i) x) (K i) (f i) y).card) ∧
      ∃ i ∈ I, ∃ A ∈ crosses (pairs (U i) x) (K i) (f i) y,
        f i A ∉ F ∧ insert x (f i A) ∈ U i ∧
        ∃ z ∈ f i A, z ∉ A ∧ ∀ D ∈ F, D ⊆ insert x (f i A) → z ∈ D → x ∈ D := by
  obtain ⟨y, hy, hv⟩ := h.split hx hK
  have he : mass I U ≤ 2 * (countAt I U y +
      ∑ i ∈ I, (crosses (pairs (U i) x) (K i) (f i) y).card) := by
    unfold countAt
    rw [← sum_add_distrib]
    apply hv.trans
    apply Nat.mul_le_mul_left
    refine sum_le_sum fun i hi => ?_
    have := (hf i hi).gain y
    have := project_degree (mem_erase.mp hy).1 (U i)
    omega
  refine ⟨y, hy, he, ?_⟩
  have hp : 0 < ∑ i ∈ I, (crosses (pairs (U i) x) (K i) (f i) y).card := by
    have := h.small y
    omega
  obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨A, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hi')
  exact ⟨i, hi, A, ha, (hf i hi).forcing (hK i hi).toLayer (h.layers i hi)
    h.closed (mem_filter.mp ha).1⟩

end Frankl
