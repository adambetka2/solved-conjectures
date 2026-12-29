module

public import Fusion.Geometry.MovingEdge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Island

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ζ ν l s C : ℝ} {c : Cell}

theorem moving_focus (hr : D.peakRange S X K V) (hl : D.sheltered S X K l)
    {C₁ C₂ δ v h : ℝ} (hd : δ ∈ Ioc 0 1)
    (hδ : D.P.p ≠ 0 → δ*D.P.w ≤ (1+S.M)*v/2)
    (h₁ : shearLower D.P.R D.C.Q (D.coefficient S) ν l s (1/S.M) C₁)
    (h₂ : shearInterior D.P.R D.C.Q (D.coefficient S) ν l s (1/S.M) δ D.P.p C₂)
    (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I) (hv : 0 ≤ v)
    (hv' : |u-ξ-X.offset S D.P k| ≤ X.radius S D.P k-v+D.rim S K V h)
    {ha : 0 < a} {F : Flux c} (hf : D.driven S X k ξ u ν a ha ζ c F) :
    let H := D.lowerSlope S K V/2*h
    let r := √(D.P.R*H)
    let g := if D.P.p = 0 then s / 32 else s * (δ / (64 * (D.P.p + 1 : ℝ)))
    0 < H → H ≤ D.C.Q → max C₁ C₂ * (c.a+c.R*ζ) ≤ H → r ≤ δ*D.P.w →
      ∃ y, |y| ≤ D.C.Q ∧ g * (r/D.P.w) ≤ F.openBand 1 (y-H) (y+H) := by
  intro H r g hH hH' hC hw
  obtain ⟨w,hs⟩ := shear_cell hr hl hk hξ hu hf
  obtain ⟨had,_,hR,hQ,hm,hw',hb,hp⟩ := flow_admissible hr hk hξ hu hf.1
  have hc : 0 ≤ c.a+c.R*ζ := add_nonneg c.layer.le (mul_nonneg c.span.le hs.cross.1)
  have hc' : c.b ≤ c.w := by rw [hw',hb]; exact hr.2.2.2.2.1
  have hm₀ : 0 < c.m := hm.symm ▸ hr.1.1
  have hm₁ : c.m ≤ 1 := hm.symm ▸ S.small.le
  have hq : 1 ≤ c.m*(1/S.M)^2 := by rw [hm]; exact (tilt_factor hr.1.1).2
  rw [← hw'] at hw ⊢
  by_cases hz : D.P.p = 0
  · obtain ⟨z,hz',hj⟩ := rim_point hr hk hξ hu hf.1 hz (h := h) (by linarith)
    refine ⟨_,focus_inside had hR hQ hz',?_⟩
    rw [show g = s/32 from ite_eq_left hz]
    have hC' := (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hc).trans hC
    exact (h₁ c F k _ ζ w hR hQ hs hm₀ hm₁ hq H hH hH' hC' z hj).2
      hc' (hp.trans hz) (hw.trans (mul_le_of_le_one_left c.thickness hd.2)) hz'
  rw [rim,ite_eq_right hz,add_zero] at hv'
  obtain ⟨z,hz',hj⟩ := (fold_clearance hr hk hξ hu hf.1).1 v hv hv'
  have hu' : |z-c.d| ≤ c.w+c.b-δ*c.w :=
    hz'.trans (sub_le_sub_left (by rw [hw']; exact hδ hz) _)
  have hz₀ : |z-c.d| ≤ c.w+c.b :=
    hu'.trans (sub_le_self _ (mul_nonneg hd.1.le c.thickness))
  refine ⟨_,focus_inside had hR hQ hz₀,?_⟩
  rw [show g = s * (δ / (64 * (D.P.p + 1 : ℝ))) from ite_eq_right hz]
  have hC' := (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hc).trans hC
  refine h₂ c F k _ ζ w hR hQ hp hs hm₀ hm₁ hq hc' H hH hH' hC' hw z hu' ?_
  rw [hj,abs_zero]
  positivity

end Fusion.Geometry.Hardware
