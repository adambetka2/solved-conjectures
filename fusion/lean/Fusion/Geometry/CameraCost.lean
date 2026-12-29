module

public import Fusion.Geometry.LabelCamera

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport

namespace Camera

variable {D : Hardware} {S : Section} {K V : ℝ} {c : Cell} {F : Flux c}
  {P : Camera c} {J : Detector} {lids : Bool} {q : J.Counts}

theorem charge_nonneg (J : Detector) (F : Flux c) (lids : Bool) : 0 ≤ charge J F lids := by
  refine add_nonneg J.allowance_nonneg ?_
  split
  · exact le_rfl
  · exact mul_nonneg J.span_nonneg F.escape_nonneg

theorem error (h : D.legFits S K V) (hp : D.planeError S K V < D.planeDistance S)
    (hx : c.R = D.P.R) (hy : c.Q = D.C.Q) (ha : J.A = D.P.R * D.C.Q)
    (hF : F.total = 1) (hq : P.report D S K V J F lids q) :
    |J.score q - F.labelMoment| ≤ charge J F lids := by
  have hi : ProbeClass J.A id := ⟨rfl,fun _ _ _ _ => le_rfl⟩
  have he := ((label_reading.2 D S K V h hp c hx hy F hF J ha P lids q hq).2 id hi).1
  simpa only [Detector.transform, Detector.score, id_eq, Flux.labelMoment,
    mul_comm (q _) _] using he

end Camera

theorem camera_cost : CameraTarget := by
  intro D S K V h hp c hx hy F hF
  constructor
  · intro T ht σ hs
    obtain ⟨⟨ha,hb⟩,_⟩ := Survey.surveys h hp ht hs
    exact Hardware.landing_exists ha hb F hy
  intro J ha P l q hq
  have hq' := Camera.error h hp hx hy ha hF hq
  refine ⟨hq',?_⟩
  intro G hG P' l' r hr
  have hr' := Camera.error h hp hx hy ha hG hr
  exact ⟨div_nonneg (add_nonneg (Camera.charge_nonneg J F l) (Camera.charge_nonneg J G l'))
    (by norm_num), Detector.contrast_distance hq' hr'⟩

end Fusion.Geometry
