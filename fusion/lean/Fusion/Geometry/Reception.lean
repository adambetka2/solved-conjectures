module

public import Fusion.Geometry.Impact

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real

variable {K V k v A Z u s y z : ℝ} {S : Section} {D : Hardware} {U Y : ℝ → ℝ}

theorem leg_tolerance (hb : D.legFits S K V) : 0 ≤ D.labelError V :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.1.le)
    (add_nonneg (mul_nonneg D.C.growing D.depth.le)
      (mul_nonneg (add_nonneg D.P.span.le D.C.growing) D.C.shrinking))) D.P.span.le

theorem hit_registration (hb : D.legFits S K V) (hk : k ∈ Ioc 0 K) (hs : |s| = 1)
    (hr : D.C.ray D.P.R U Y) (hi : D.impact V (Magnet.mk k S.M A Z u) s U Y v) :
    let B := Magnet.mk k S.M A Z u
    B.register D.C.D D.P.R s (B.backY (s * U v) (Y v)) = U v * Y v / D.P.R := by
  let B := Magnet.mk k S.M A Z u
  obtain ⟨hx,hy,_⟩ := leg_chart (A := A) (Z := Z) (u := u) hb hk hs hr ⟨hi.1.1.le,hi.1.2⟩
  have he : B.backX (s * U v) (Y v) = s * D.C.D := hi.2.2
  have hm : s * (s * U v) = U v := by
    rcases (abs_eq zero_le_one).mp hs with rfl|rfl <;> ring
  change B.register _ _ _ _ = _
  rw [Magnet.register, ← he, hx, hy, hm]

theorem hit_bounds (hb : D.legFits S K V) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hs : |s| = 1)
    (hi : D.reaches V (Magnet.mk k S.M A Z u) s z y) :
    let B := Magnet.mk k S.M A Z u
    y ∈ D.slab K V B s ∧ |y| ≤ D.C.B ∧ |B.register D.C.D D.P.R s y - z| ≤ D.labelError V := by
  let B := Magnet.mk k S.M A Z u
  obtain ⟨U,Y,v,hr,rfl,hv,rfl⟩ := hi
  have hw : v ∈ Icc 1 V := ⟨hv.1.1.le,hv.1.2⟩
  have he := return_error hk hb.2.2.1 (leg_span hs hr hw)
  have hy := (D.stretch_range hr hw).2.2
  have hl : |B.backY (s * U v) (Y v) - B.center D.C.D s| ≤ D.stripHeight K V := by
    have hh : B.backX (s * U v) (Y v) = s * D.C.D := hv.2.2
    rw [Magnet.backY,hh,Magnet.center,add_assoc,add_sub_cancel_left]
    exact (abs_add_le _ _).trans (add_le_add hy he)
  have hm : |B.center D.C.D s| ≤ S.M * D.C.D + S.M * S.F + S.T + S.I := by
    unfold Magnet.center
    apply (abs_sub _ _).trans
    apply add_le_add _ hu
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_sub _ _).trans ?_) ht.2.2
    simp only [B, abs_mul, hs, one_mul, abs_of_nonneg S.nonneg,abs_of_pos D.C.distance]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2.1 S.nonneg)
  refine ⟨?_,?_,?_⟩
  · rw [slab,mem_Icc]
    exact ⟨by linarith [abs_le.mp hl],by linarith [abs_le.mp hl]⟩
  · have hh := (abs_sub_abs_le_abs_sub _ _).trans hl
    apply le_trans _ hb.2.2.2.2.2
    exact (sub_le_iff_le_add'.mp hh).trans (add_le_add hm le_rfl)
  · rw [hit_registration hb hk hs hr hv,div_sub' D.P.span.ne',abs_div,abs_of_pos D.P.span]
    exact div_le_div_of_nonneg_right (label_motion hr hw) D.P.span.le

theorem reception (hb : D.legFits S K V) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hs : |s| = 1) :
    D.receives K V (Magnet.mk k S.M A Z u) s := by
  refine ⟨fun _ _ hr => ⟨fun _ hv => leg_chart hb hk hs hr hv,
    leg_contact hb hk ht hu hs hr⟩,fun _ _ h => hit_bounds hb hk ht hu hs h,?_⟩
  intro z hz
  have hr := D.exact_leg hz
  obtain ⟨v,hv⟩ := leg_contact hb hk ht hu hs hr
  refine ⟨hr,v,hv,?_⟩
  have hp := zero_lt_one.trans hv.1.1
  have hr' := D.P.span
  rw [hit_registration hb hk hs hr hv]
  field_simp

end Fusion.Geometry.Hardware
