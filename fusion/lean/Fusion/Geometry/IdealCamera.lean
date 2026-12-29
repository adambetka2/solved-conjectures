module

public import Fusion.Geometry.SwirlDrive
public import Fusion.Geometry.CameraCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Rig

open Set Real Transport Island

open MeasureTheory

variable {T : Rig} {e β ω σ : ℝ} {F : Flux T.c} {P : Camera T.c}

theorem registered (hr : T.ready) (hs : |σ| = 1) :
    T.D.receives T.K T.V T.E.B σ ∧ T.D.registered T.S T.K T.V T.E.B σ :=
  (Survey.surveys hr.2.1 hr.2.2.1 (survey_valid hr) hs).1

theorem exact_camera (hr : T.ready) (F : Flux T.c) : ∃ P, T.exactCamera F P := by
  obtain ⟨hu,hu'⟩ := registered hr abs_one
  obtain ⟨hd,hd'⟩ := registered hr (by norm_num : |(-1:ℝ)| = 1)
  obtain ⟨up,h₁,h₂⟩ := Hardware.exact_landing hu hu' F (radii hr).2
  obtain ⟨down,h₃,h₄⟩ := Hardware.exact_landing hd hd' F (radii hr).2
  exact ⟨⟨⟨T.E.B,T.E.B,0⟩,up,down,fun _ => id⟩,rfl,rfl,⟨h₁,h₂⟩,h₃,h₄⟩

theorem exact_calibration (hr : T.ready) (hp : T.exactCamera F P)
    {J : Detector} (hj : T.D.P.R*T.D.labelError T.V ≤ J.δ) :
    P.calibrated T.D T.S T.K T.V J F := by
  unfold Camera.calibrated
  rw [hp.1,hp.2.1]
  refine ⟨survey_valid hr,hp.2.2.1.1,hp.2.2.2.1,?_⟩
  intro σ _
  exact ⟨by simpa [Survey.bound] using hj,measurable_id,fun y => by simp⟩

theorem exact_coordinate (hr : T.ready) (hs : |σ| = 1)
    {μ : Landing T.c} (hf : T.exactFace σ F μ) :
    let A : Survey := ⟨T.E.B,T.E.B,0⟩
    ∀ᵐ z ∂(μ : Measure (Segment T.c.Q × ℝ)),
      A.reading T.D T.K T.V σ z.2 = σ*T.c.R*z.1.val := by
  intro A
  filter_upwards [hf.1.2,hf.2] with z hz he
  have hh : z.2 ∈ T.D.slab T.K T.V A.model σ := ((registered hr hs).1.2.1 _ _ hz).1
  have hb := A.adjust_error (y := z.2) σ hh
  rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hb
  rw [Survey.reading,hb,(radii hr).1]
  exact congrArg (fun x => σ*T.D.P.R*x) he

theorem exact_bins (hr : T.ready) (hs : |σ| = 1) (J : Detector)
    {μ : Landing T.c} (hf : T.exactFace σ F μ) :
    let A : Survey := ⟨T.E.B,T.E.B,0⟩
    J.bins μ (fun z => A.reading T.D T.K T.V σ z.2) =
      J.bins (oriented F.plus F.minus σ) (fun z => σ*T.c.R*z.val) := by
  intro A
  funext i
  have hm : MeasurableSet {z : Segment T.c.Q | J.index (σ*T.c.R*z.val) = i} :=
    measurableSet_eq_fun (J.index_measurable.comp
      (measurable_const.mul measurable_subtypeVal)) measurable_const
  rw [Detector.bins,Detector.bins,Measure.real,Measure.real,← hf.1.1,
    Measure.map_apply measurable_fst hm]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [exact_coordinate hr hs hf] with z hz
  change J.index (A.reading T.D T.K T.V σ z.2) = i ↔ J.index (σ*T.c.R*z.1.val) = i
  rw [hz]

end Fusion.Geometry.Rig
