module

public import Fusion.Geometry.ChannelEnds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

theorem label_calibration : LabelCalibrationTarget := by
  intro D S K V h hp k hk A Z u ht hu J ha hd B q p s hs η hη
  have hr : D.receives K V B 1 := (physical_arrival D S K V h k hk A Z u 1 ht hu abs_one).1
  let v := min η J.radius
  have hv : 0 < v := lt_min hη (div_pos (sub_pos.mpr hd) (by positivity))
  have he : v ≤ J.radius := min_le_right _ _
  obtain ⟨f,r,hf,hr',hf',hr''⟩ := Detector.lit_ends hr ha hd hv he
  refine ⟨f,-D.P.R,r,D.P.R,hf,hr',?_⟩
  intro g hg hm
  constructor
  · simp only [Detector.response,Detector.lower,hf',neg_mul,ha]
  simp only [Detector.response,Detector.upper,hr'',←ha,mem_Icc]
  have h₁ (i : J.Channel) : J.weight i+J.bias-v ≤ J.weight i+J.bias :=
    sub_le_self _ hv.le
  have h₂ (i : J.Channel) : |J.weight i+J.bias| ≤ J.A := by
    rw [J.last_edge,abs_le]
    constructor <;> linarith [(J.level_range i.succ).1,(J.level_range i.succ).2,J.error.1]
  have h₃ (i : J.Channel) : |J.weight i+J.bias-v| ≤ J.A := by
    rw [J.last_edge,abs_le]
    constructor <;> linarith [J.cut_gap i,(J.level_range i.castSucc).1,
      (J.level_range i.succ).2,J.error.1]
  constructor
  · have h₄ (i : J.Channel) (_ : i ∈ Finset.univ) :
        p i*g (J.weight i+J.bias)-p i*g (J.weight i+J.bias-v) ≤ p i*v := by
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hs.2.1 i)
      have hi := hg.2 _ _ (h₂ i) (h₃ i)
      rw [sub_sub_cancel,abs_of_pos hv] at hi
      exact (abs_le.mp hi).2
    have hh := Finset.sum_le_sum h₄
    rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hh
    have hp' : (∑ i, p i) ≤ 1 := by linarith [hs.2.2.1,hs.1]
    have hv' : v ≤ η := min_le_left _ _
    linarith only [hh,mul_le_mul_of_nonneg_right hp' hv.le,hv']
  · exact add_le_add_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hm (h₁ i)) (hs.2.1 i)) _

end Fusion.Geometry
