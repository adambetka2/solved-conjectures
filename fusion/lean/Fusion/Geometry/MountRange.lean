module

public import Fusion.Geometry.MountReading

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Probe Imaging MeasureTheory

variable {O : Optic} {A : Mount} {j J r x y z u v t h s Ω : ℝ} {c : Cell}

theorem limit_small (O : Optic) : O.L ≤ O.H.R/64 := by
  unfold L W
  linarith only [O.narrow,O.H.span]

theorem tied_range (O : Optic) : O.L ∈ Icc 0 (O.H.R/64) :=
  ⟨O.limit_pos.le,O.limit_small⟩

theorem protected_interval (hc : O.matched j c) (hm : O.mounted c A)
    (hr : r ∈ Icc 0 (O.H.R/64)) :
    A.L < O.lo+r ∧ O.lo+r < A.secant-r ∧ A.secant+r < O.hi-r := by
  obtain ⟨hl,hu⟩ := pivot_interval hc hm
  rw [(pitch_data hc hm).2.1,lo,hi]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hu,hr.1,hr.2,O.H.span,O.limit_small]

theorem allowed (hc : O.matched j c) (hm : O.mounted c A)
    (hr : r ∈ Icc 0 (O.H.R/64)) (hb : A.balance r J) : J ∈ O.commands r := by
  obtain ⟨_,h₁,h₂⟩ := protected_interval hc hm hr
  obtain ⟨K,hK,he⟩ := A.balance_exists hr.1
  rw [Mount.balance_unique hr.1 hK hb]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp he).1,(abs_le.mp he).2]

theorem minimizer_range (hc : O.matched j c) (hm : O.mounted c A)
    (hr : r ∈ Icc 0 (O.H.R/64)) (J : ℝ) :
    IsMinOn (A.fixedWidth r) (O.commands r) J ∧ J ∈ O.commands r ↔
      J ∈ O.minimizers A r := by
  obtain ⟨hl,h₁,h₂⟩ := protected_interval hc hm hr
  have ha : O.lo+r ≤ O.hi-r := by linarith only [hr.1,h₁,h₂]
  have hw : A.L ≤ O.lo+r := hl.le
  have hh : A.L+r ≤ A.secant := by linarith only [h₁,hl]
  have hi : A.secant-r ∈ Icc (O.lo+r) (O.hi-r) :=
    ⟨h₁.le,by linarith only [h₂,hr.1]⟩
  have he : A.switch r = A.secant-r := by rw [Mount.switch,ite_eq_left hh]
  have hp : min A.L (A.switch r) = A.L := min_eq_left (by rw [he]; linarith only [hh])
  rw [commands,(A.fixed_band hr.1).clipped ha J,Mount.first,Mount.last,hp,he,
    (pitch_data hc hm).2.1,minimizers]
  rw [(pitch_data hc hm).2.1] at hw
  rcases lt_trichotomy r O.L with h|h|h
  · rw [ite_eq_left h,ite_eq_left h.le,Mount.clip_inside hi]
    simp [h]
  · rw [ite_eq_right (not_lt.mpr h.ge),ite_eq_left h.le,ite_eq_left h,
      Mount.clip_inside hi,Mount.clip_low ha hw,ite_eq_right (not_lt.mpr h.ge)]
  rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right h.not_ge,ite_eq_right (ne_of_gt h),
    Mount.clip_low ha hw,ite_eq_right (not_lt.mpr h.le)]
  simp

theorem allowed_range (hc : O.matched j c) (hm : O.mounted c A)
    (hr : r ∈ Icc 0 (O.H.R/64)) : O.rangeLaw A r := by
  obtain ⟨J,hb,_⟩ := A.balance_exists hr.1
  have hj := allowed hc hm hr hb
  have hl := hj.1.trans hj.2
  have hq := (Mount.read_band hr.1 hb).clipped hl J
  rw [Mount.clip_inside hj] at hq
  exact ⟨⟨J,hj⟩,fun _ hu => ⟨covered_range hu,calibrated_widths hc hm hr.1 hu⟩,
    ⟨J,hj,hb,(hq.mpr ⟨le_rfl,le_rfl⟩).1⟩,minimizer_range hc hm hr⟩

theorem small_cover (hc : O.matched j c) (hm : O.mounted c A) (hb : A.balance O.L J) :
    O.recentered O.L J (33*O.W^2/16) := by
  have hj := allowed hc hm O.tied_range hb
  rw [(calibrated_widths hc hm O.limit_pos.le hj _).1]
  obtain ⟨K,hK,he⟩ := A.balance_exists O.limit_pos.le
  rw [Mount.balance_unique O.limit_pos.le hb hK] at he
  refine (A.width_cap O.limit_pos.le J).trans ?_
  obtain ⟨hw,hl,_⟩ := pitch_data hc hm
  rw [hw,hl]
  have hz := mul_le_mul_of_nonneg_left he O.limit_pos.le
  unfold L at *
  linarith only [hz]

theorem fixed_cost (hc : O.matched j c) (hm : O.mounted c A)
    (hj : J ∈ O.commands O.L) (hh : O.constantCenter O.L J h) :
    31*O.H.R*O.W/128 ≤ h := by
  have he := (calibrated_widths hc hm O.limit_pos.le hj h).2.mp hh
  have hi := (A.position_charge O.limit_pos.le J).trans he
  have hs : O.lo ≤ |J|+A.L := by
    linarith only [hj.1,le_abs_self J,O.limit_pos,A.span_pos]
  have hg := (mul_le_mul_of_nonneg_left hs O.limit_pos.le).trans hi
  unfold L lo at hg
  linarith only [hg]

theorem contrast (hc : O.matched j c) (hm : O.mounted c A) : O.priceGap A := by
  refine ⟨(protected_interval hc hm O.tied_range).2.1,fun _ hb =>
    ⟨allowed hc hm O.tied_range hb,small_cover hc hm hb⟩,?_⟩
  intro J hj
  refine ⟨fun _ => fixed_cost hc hm hj,?_⟩
  intro he
  have hh : O.W ≤ O.H.R/128 := O.narrow
  linarith only [fixed_cost hc hm hj he,mul_le_mul_of_nonneg_left hh O.radius_pos.le,
    sq_pos_of_pos O.radius_pos]

end Fusion.Geometry.Optic
