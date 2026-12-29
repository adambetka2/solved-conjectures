module

public import Fusion.Geometry.OpticalPose

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Probe Imaging MeasureTheory

variable {O : Optic} {A : Mount} {j J r x y z u v t h s Ω : ℝ} {c : Cell}

variable {P : Survey} {F : Flux c} {q : Camera c}

theorem survey_error (hp : O.surveyed j P) (s : ℝ) :
    P.bound O.device O.station O.H.K 8 s ≤ O.charge := by
  obtain ⟨he,hv,ht,ha,hz,hu⟩ := hp
  have hm : P.model.m = 1/4 := hv.2.2.2.1
  have hc : |P.model.center O.device.C.D s - P.actual.center O.device.C.D s| ≤
      9*O.Δ/4 := by
    rw [he,Magnet.center,Magnet.center,hm]
    change |1/4*(s*O.device.C.D)-1/4*P.model.A+P.model.Z-P.model.u -
      (1/4*(s*O.device.C.D)-1/4*(O.field j).A+(O.field j).Z-(O.field j).u)| ≤ _
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hz).1,
      (abs_le.mp hz).2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hn : |P.model.translation-P.actual.translation| ≤ 43*O.Δ/16 := by
    rw [he,Magnet.translation,Magnet.translation,hm,abs_le]
    simp only [field] at ha hz hu ⊢
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hz).1,
      (abs_le.mp hz).2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hd := O.H.span
  have h₁ := mul_le_mul_of_nonneg_left O.total_error hd.le
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left O.margin.2.2 hd.le) (add_le_add ht hc)
    (add_nonneg hv.2.2.2.2.2.2.2.2 (abs_nonneg _)) (by positivity)
  have h₃ := mul_le_mul O.distortion.2 hn (abs_nonneg _) (by positivity)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  unfold charge
  linarith only [mul_pos hd O.clear]

theorem charge_pos (O : Optic) : 0 < O.charge := by
  have := O.H.span
  have := O.clear
  unfold charge
  positivity

theorem qualified (hf : F.total = 1) (hq : O.metered j F q) :
    calibrated (O.rig j c) F q O.charge := by
  obtain ⟨hp,hu,hd,hq⟩ := hq
  refine ⟨hp.2.1,hp.1,hu,hd,fun _ => O.charge,?_,fun s hs =>
    ⟨O.charge_pos.le,survey_error hp s,hq s hs⟩⟩
  have h₁ : load F.plus+load F.minus ≤ 1 := by
    rw [Flux.total,Flux.escape] at hf
    linarith only [hf,load_nonneg F.high,load_nonneg F.low]
  rw [← add_mul]
  exact mul_le_of_le_one_left O.charge_pos.le h₁

theorem available (hr : (O.rig j c).ready) (F : Flux c) : ∃ q, O.metered j F q := by
  obtain ⟨p,hp⟩ := Rig.exact_camera hr F
  refine ⟨p,⟨?_,?_,?_,?_,?_,?_⟩,hp.2.2.1.1,hp.2.2.2.1,?_⟩
  · rw [hp.1]
    rfl
  · rw [hp.1]
    exact Rig.survey_valid hr
  · rw [hp.1]
    exact O.clear.le
  · rw [hp.1]
    change |(O.field j).A-(O.field j).A| ≤ _
    simpa using O.clear.le
  · rw [hp.1]
    change |(O.field j).Z-(O.field j).Z| ≤ _
    simpa using O.clear.le
  · rw [hp.1]
    change |(O.field j).u-(O.field j).u| ≤ _
    simpa using O.clear.le
  intro s _
  rw [hp.2.1,hp.1]
  exact ⟨measurable_id,fun y => by simp⟩

theorem accurate (hr : (O.rig j c).ready) : O.precision j c := by
  obtain ⟨_,_,_,hh⟩ := camera_space _ hr
  intro F hf
  refine ⟨available hr F,?_⟩
  intro q hq
  have hp := qualified hf hq
  have he := (hh F hf).2.2.2
  exact ⟨hp,(he 0 O.charge q le_rfl O.charge_pos.le hp).1,
    fun ε hε => (he ε O.charge q hε O.charge_pos.le hp).2⟩

end Fusion.Geometry.Optic
