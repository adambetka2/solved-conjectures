module

public import Fusion.Geometry.PlateProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

theorem plate_reading : PlateReadingTarget := by
  intro D S K V h hp T ht σ hs
  obtain ⟨⟨ha,_⟩,⟨_,hb⟩,hc,hd⟩ := Survey.surveys h hp ht hs
  obtain ⟨hu,hv⟩ := Survey.order h ht hb
  refine ⟨hu,hv,?_⟩
  intro z y y' hz hy
  let Z := T.actual.center D.C.D σ
  let Z' := T.model.center D.C.D σ
  let t := y-Z
  let w := Z'+t
  let g := σ * D.P.R
  let p := T.model.register D.C.D D.P.R σ
  let q := T.actual.register D.C.D D.P.R σ
  let x := T.adjusted D K V σ y'
  have hg : |g| = D.P.R := by unfold g; rw [abs_mul,hs,one_mul,abs_of_pos D.P.span]
  obtain ⟨hw,_,hl⟩ := ha.2.1 _ _ hz
  have ht' : |t| ≤ D.stripHeight K V := Hardware.slab_offset hw
  have hz' : w-Z' = t := add_sub_cancel_left _ _
  have hw' : w ∈ D.slab K V T.model σ := Survey.on_slab (by
    change |w-Z'| ≤ _
    rw [hz']
    exact ht')
  have hx : |x-w| ≤ T.tolerance + |Z'-Z| := by
    refine (T.adjust_error σ hw').trans ((abs_sub_le y' y w).trans (add_le_add hy ?_))
    change |y-(Z'+(y-Z))| ≤ _
    rw [show y-(Z'+(y-Z)) = -(Z'-Z) by ring,abs_neg]
  have hm := (Hardware.register_bounds hb (T.adjusts h σ y') hw').2
  have hr := (hb.2.1 w hw').2
  have hm' : 0 ≤ D.upperSlope S K V := (hb.1.le.trans hr.1).trans hr.2
  have h₁ : |g*p x - g*p w| ≤ D.P.R * D.upperSlope S K V * (T.tolerance + |Z'-Z|) := by
    rw [←mul_sub,abs_mul,hg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hx hm')) D.P.span.le
  have h₂ : |g*p w - g*q y| ≤ (D.stripHeight K V + K^2 * D.phaseLength S K V^3 / 3) *
      |T.model.translation - T.actual.translation| := by
    unfold g p q
    rw [Survey.slice_reading T.model D ht.2.2.2.1 ht.2.1 hs w,
      Survey.slice_reading T.actual D ht.2.2.1 (rfl : T.actual.k = T.actual.k) hs y]
    change |Survey.slice _ (_ + _ * (w-Z')) _ (w-Z') - _| ≤ _
    rw [hz']
    exact Survey.slice_estimate ht.1 hs ht' hc hd
  have h₃ : |g*q y-g*z| ≤ D.P.R * D.labelError V := by
    rw [←mul_sub,abs_mul,hg]
    exact mul_le_mul_of_nonneg_left hl D.P.span.le
  change |g*p x-g*z| ≤ _
  refine (abs_sub_le _ (g*p w) _).trans ((add_le_add h₁
    ((abs_sub_le _ (g*q y) _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  unfold Survey.bound Z' Z
  ring

end Fusion.Geometry
