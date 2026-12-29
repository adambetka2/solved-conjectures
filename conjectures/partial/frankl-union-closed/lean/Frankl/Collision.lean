module

public import Frankl.Fibres

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def ImpliesAt (F : Finset (Finset α)) (R : Finset α) (z x : α) : Prop :=
  ∀ D ∈ F, D ⊆ R → z ∈ D → x ∈ D

def StrictArrow (F : Finset (Finset α)) (z x : α) : Prop :=
  ∃ R ∈ F, z ∈ R ∧ ImpliesAt F R z x ∧ ∃ M ∈ F, M ⊆ R ∧ x ∈ M ∧ z ∉ M

def FirstLift (U : Finset (Finset α)) (W B L R : Finset α) : Prop :=
  R ∈ lifts U W B ∧ L ⊆ R ∧ ∀ T ∈ lifts U W B, L ⊆ T → T ⊆ R → T = R

theorem Layer.firstLift (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (hb : B ∈ traces F W) (hab : A ⊆ B) (hl : L ∈ lifts U W A) :
    ∃ R, FirstLift U W B L R := by
  obtain ⟨T, ht, he⟩ := mem_image.mp hb
  obtain ⟨hlu, hlw⟩ := mem_lifts.mp hl
  have hn : ((lifts U W B).filter fun R => L ⊆ R).Nonempty := by
    refine ⟨L ∪ T, mem_filter.mpr ⟨mem_lifts.mpr
      ⟨h.upper hlu (hc (h.sub hlu) ht) subset_union_left, ?_⟩, subset_union_left⟩⟩
    rw [union_inter_distrib_right, hlw, he, union_eq_right.mpr hab]
  obtain ⟨R, hr, hm⟩ := exists_min_image _ card hn
  obtain ⟨hr, hlr⟩ := mem_filter.mp hr
  exact ⟨R, hr, hlr, fun D hd hld hdr => eq_of_subset_of_card_le hdr
    (hm _ (mem_filter.mpr ⟨hd, hld⟩))⟩

theorem lifts_mono (h : G ⊆ U) : lifts G W A ⊆ lifts U W A :=
  filter_subset_filter _ h

theorem lift_collision (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (hb : B ∈ traces F W) (hab : A ⊆ B)
    (hgu : G ⊆ U) (hd : (lifts U W B).card < (lifts G W A).card) :
    ∃ L ∈ lifts G W A, ∃ M ∈ lifts U W A, ∃ R,
      L ⊂ M ∧ M ⊆ R ∧ FirstLift U W B L R := by
  classical
  have hh : ∀ L, ∃ R, L ∈ lifts U W A → FirstLift U W B L R := by
    intro L
    by_cases hl : L ∈ lifts U W A
    · obtain ⟨R, hr⟩ := h.firstLift hc hb hab hl
      exact ⟨R, fun _ => hr⟩
    · exact ⟨∅, fun hh => (hl hh).elim⟩
  choose f hf using hh
  have hmap : Set.MapsTo f ↑(lifts G W A) ↑(lifts U W B) :=
    fun L hl => (hf L (lifts_mono hgu hl)).1
  obtain ⟨L, hl, M, hm, hne, hEq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hd hmap
  have hl' : L ∈ lifts U W A := lifts_mono hgu hl
  have hm' : M ∈ lifts U W A := lifts_mono hgu hm
  have hL := hf L hl'
  have hM := hf M hm'
  rw [← hEq] at hM
  have hU : L ∪ M ∈ lifts U W A := by
    obtain ⟨hlu, hlw⟩ := mem_lifts.mp hl'
    obtain ⟨hmu, hmw⟩ := mem_lifts.mp hm'
    exact mem_lifts.mpr ⟨h.upper hlu (hc (h.sub hlu) (h.sub hmu)) subset_union_left,
      by rw [union_inter_distrib_right, hlw, hmw, union_self]⟩
  have huu : L ∪ M ⊆ f L := union_subset hL.2.1 hM.2.1
  by_cases hml : M ⊆ L
  · exact ⟨M, hm, L, hl', f L, ⟨hml, fun hlm => hne (Subset.antisymm hlm hml)⟩, hL.2.1, hM⟩
  · exact ⟨L, hl, L ∪ M, hU, f L,
      ⟨subset_union_left, fun hh => hml (subset_union_right.trans hh)⟩, huu, hL⟩

theorem FirstLift.forces (hr : FirstLift U W B L R) (h : Layer F U)
    (hc : SupClosed (↑F : Set (Finset α))) (hl : L ∈ lifts U W A)
    (hx : x ∈ R) (hxl : x ∉ L) :
    ∃ z ∈ B \ A, ImpliesAt F R z x := by
  classical
  obtain ⟨hlu, hlw⟩ := mem_lifts.mp hl
  obtain ⟨hrb, hlr, hm⟩ := hr
  have hrw := (mem_lifts.mp hrb).2
  let V := F.filter fun T => T ⊆ R ∧ x ∉ T
  have hvl : L ∈ V := mem_filter.mpr ⟨h.sub hlu, hlr, hxl⟩
  obtain ⟨M, hmv, hmax⟩ := V.exists_max_image card ⟨L, hvl⟩
  obtain ⟨hmf, hmr, hxm⟩ := mem_filter.mp hmv
  have htop : ∀ T ∈ V, T ⊆ M := by
    intro T ht
    obtain ⟨htf, htr, hxt⟩ := mem_filter.mp ht
    have hu : M ∪ T ∈ V :=
      mem_filter.mpr ⟨hc hmf htf, union_subset hmr htr, by simp [hxm, hxt]⟩
    have he := eq_of_subset_of_card_le subset_union_left (hmax _ hu)
    exact union_eq_left.mp he.symm
  have hlm := htop L hvl
  have hneq : ¬ B ⊆ M ∩ W := by
    intro hbm
    have he : M ∩ W = B := Subset.antisymm
      (hrw ▸ inter_subset_inter hmr (Subset.refl W)) hbm
    have he' := hm M (mem_lifts.mpr ⟨h.upper hlu hmf hlm, he⟩) hlm hmr
    exact hxm (he'.symm ▸ hx)
  obtain ⟨z, hz, hzm⟩ := not_subset.mp hneq
  have hw : z ∈ W := (mem_inter.mp (show z ∈ R ∩ W by rwa [hrw])).2
  have hnm : z ∉ M := fun hzM => hzm (mem_inter.mpr ⟨hzM, hw⟩)
  have hn : z ∉ A := by
    rw [← hlw]
    exact fun hh => hnm (hlm (mem_inter.mp hh).1)
  refine ⟨z, mem_sdiff.mpr ⟨hz, hn⟩, ?_⟩
  intro D hd hdr hzd
  by_contra hxd
  exact hnm (htop D (mem_filter.mpr ⟨hd, hdr, hxd⟩) hzd)

theorem lift_drop (h : Layer F U) (hc : SupClosed (↑F : Set (Finset α)))
    (hb : B ∈ traces F W) (hab : A ⊆ B)
    (hgu : G ⊆ U) (hd : (lifts U W B).card < (lifts G W A).card) :
    ∃ L ∈ lifts G W A, ∃ M ∈ lifts U W A, ∃ R ∈ lifts U W B,
      L ⊂ M ∧ M ⊆ R ∧ FirstLift F W B L R ∧ ∀ x ∈ M \ L,
        x ∉ W ∧ ∃ z ∈ B \ A, ImpliesAt F R z x ∧ StrictArrow F z x := by
  obtain ⟨L, hl, M, hm, R, hlm, hmr, hr⟩ := lift_collision h hc hb hab hgu hd
  have hh : FirstLift F W B L R := by
    refine ⟨lifts_mono h.sub hr.1, hr.2.1, ?_⟩
    intro T ht hlt htr
    obtain ⟨htf, htw⟩ := mem_lifts.mp ht
    exact hr.2.2 T (mem_lifts.mpr ⟨h.upper (hgu (mem_lifts.mp hl).1) htf hlt, htw⟩) hlt htr
  refine ⟨L, hl, M, hm, R, hr.1, hlm, hmr, hh, ?_⟩
  intro x hx
  obtain ⟨hxm, hxl⟩ := mem_sdiff.mp hx
  have he : M ∩ W = L ∩ W := (mem_lifts.mp hm).2.trans (mem_lifts.mp hl).2.symm
  have hnx : x ∉ W := by
    intro hxw
    have hh : x ∈ M ∩ W := mem_inter.mpr ⟨hxm, hxw⟩
    rw [he] at hh
    exact hxl (mem_inter.mp hh).1
  obtain ⟨z, hz, hz'⟩ := hr.forces h hc (lifts_mono hgu hl) (hmr hxm) hxl
  obtain ⟨hzb, hza⟩ := mem_sdiff.mp hz
  have hzr : z ∈ R ∩ W := by rwa [(mem_lifts.mp hr.1).2]
  refine ⟨hnx, z, hz, hz', R, h.sub (mem_lifts.mp hr.1).1, (mem_inter.mp hzr).1, hz',
    M, h.sub (mem_lifts.mp hm).1, hmr, hxm, ?_⟩
  intro hzm
  apply hza
  rw [← (mem_lifts.mp hm).2]
  exact mem_inter.mpr ⟨hzm, (mem_inter.mp hzr).2⟩

theorem StrictArrow.lift (ha : StrictArrow (traces F W) z x)
    (hc : SupClosed (↑F : Set (Finset α))) : StrictArrow F z x := by
  obtain ⟨R, hr, hzr, hz, M, hm, hmr, hxm, hzm⟩ := ha
  have hzw := trace_sub hr hzr
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hr
  obtain ⟨D, hd, rfl⟩ := mem_image.mp hm
  refine ⟨T ∪ D, hc ht hd, mem_union_left _ (mem_inter.mp hzr).1, ?_, D, hd,
    subset_union_right, (mem_inter.mp hxm).1, fun h => hzm (mem_inter.mpr ⟨h, hzw⟩)⟩
  intro Q hQ hsub hzQ
  have he : Q ∩ W ⊆ T ∩ W := by
    have hh := inter_subset_inter hsub (Subset.refl W)
    rwa [union_inter_distrib_right, union_eq_left.mpr hmr] at hh
  exact (mem_inter.mp (hz _ (mem_image_of_mem (fun A => A ∩ W) hQ) he
    (mem_inter.mpr ⟨hzQ, hzw⟩))).1

end Frankl
