module

public import Fusion.Geometry.EdgeResponse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport

theorem focal_shape : FocalShapeTarget := by
  intro D S X k ξ u c hm hk _ _ _ _ hc
  let r := D.P.w + D.P.b
  let j := deriv (Island.sampleLabel c k)
  have he := hc.2.2.2.2.2.2.2.2
  have hr : 0 < r := add_pos_of_nonneg_of_pos D.P.thickness D.P.width
  have hm' : 0 < c.m := by rwa [he]
  have hu : c.m ≤ 1 := by rw [he]; exact S.small.le
  have hD : 0 < 1 + S.M := by positivity
  obtain ⟨hl,hh⟩ := CoilLine.endpoints hk hc
  change j (c.d-r) = _ at hl
  change j (c.d+r) = _ at hh
  obtain ⟨h₁,h₂⟩ := CoilLine.radius_bounds hm hk hc
  refine ⟨CoilLine.slope_law hk hc,hl,hh,h₁,h₂,?_,?_⟩
  · intro v hv hv' hd
    have hc' : Continuous j := continuous_iff_continuousAt.mpr fun x =>
      (Island.sample_second c hk x).continuousAt
    have hj₁ : (1 + S.M) * v ≤ j (c.d-r) := by
      rw [hl]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hd).1]) hD.le
    have hj₂ : j (c.d+r) ≤ (1 + S.M) * (-v) := by
      rw [hh]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hd).2]) hD.le
    have hp := mul_nonneg hD.le hv
    obtain ⟨z,⟨ha,hb⟩,hz⟩ := intermediate_value_Icc' (show c.d-r ≤ c.d+r by linarith)
      hc'.continuousOn (show 0 ∈ Icc (j (c.d+r)) (j (c.d-r)) from ⟨by linarith, by linarith⟩)
    have h₃ : j (c.d-r) - j z ≤ 2 * (z - (c.d-r)) := (Island.slope_drop hk hm' hu ha).2
    have h₄ : j z - j (c.d+r) ≤ 2 * (c.d+r-z) := (Island.slope_drop hk hm' hu hb).2
    exact ⟨z,abs_le.mpr ⟨by linarith, by linarith⟩,hz⟩
  · intro v hv hd
    have hmo : Antitone j := by
      intro x y hxy
      exact sub_nonneg.mp ((mul_nonneg (by positivity)
        (sub_nonneg.mpr hxy)).trans (Island.slope_drop hk hm' hu hxy).1)
    have hp := mul_nonneg hD.le hv
    rcases le_abs.mp hd with h|h
    · have hJ : (1 + S.M) * v ≤ j (c.d+r) := by
        rw [hh]
        exact mul_le_mul_of_nonneg_left (by linarith) hD.le
      refine ⟨Or.inr (hp.trans hJ),?_⟩
      intro x hx
      exact hJ.trans ((hmo (by linarith [(abs_le.mp hx).2] : x ≤ c.d+r)).trans (le_abs_self _))
    have hJ : j (c.d-r) ≤ (1 + S.M) * (-v) := by
      rw [hl]
      exact mul_le_mul_of_nonneg_left (by linarith) hD.le
    refine ⟨Or.inl (by linarith),?_⟩
    intro x hx
    apply le_trans _ (neg_le_abs _)
    change (1 + S.M) * v ≤ -j x
    linarith [hmo (by linarith [(abs_le.mp hx).1] : c.d-r ≤ x)]

end Fusion.Geometry
