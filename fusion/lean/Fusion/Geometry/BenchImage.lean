module

public import Fusion.Geometry.BenchFit
public import Fusion.Geometry.CameraCost
public import Fusion.Transport.VoltageDecision
public import Fusion.Transport.DriftDecision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Bench

open Set Real Transport Island

variable {H : Bench} {B : Magnet} {c : Cell} {F : Flux c}

theorem placement (hh : H.ready) (hb : H.setting B) (hc : H.matched B c) :
    Island.admissible c B.k H.θ ∧ c.reversalRange B.k H.θ ∧ B.k*c.R ≤ 1/50 := by
  obtain ⟨hk,_,ht,hu⟩ := hb
  obtain ⟨hx,hy,_,_,_,_⟩ := Hardware.bend_sizing hc
  change c.R = H.R at hx
  change c.Q = H.R at hy
  have hk' : B.k*c.R ≤ 1/50 := by
    rw [hx]
    have := H.span
    unfold K at hk
    exact (mul_le_mul_of_nonneg_right hk.2 this.le).trans_eq (by field_simp)
  have he := Hardware.admissible_bend H.clearance.1 hk ht hu hc
  refine ⟨he,⟨hy.trans hx.symm,hk'.trans (by norm_num),hx.symm ▸ hh.2,
    hc.1.trans_le (hx.symm ▸ hh.1),?_⟩,hk'⟩
  intro x h
  obtain ⟨hu₁,hu₂,_⟩ := Hardware.input_bound hc ht hu h
  have hd := Hardware.input_bend hc hk h
  rw [hx]
  exact ⟨(abs_add_le _ _).trans ((add_le_add hu₁ hd).trans H.design.2.1),
    (abs_add_le _ _).trans ((add_le_add hu₂ hd).trans H.design.2.2)⟩

theorem nominal (hb : H.setting B) :
    H.surveyed B ⟨B,B,0⟩ := by
  have hn : 0 ≤ H.tolerance := div_nonneg H.span.le (by norm_num)
  obtain ⟨hk,hm,ht,hu⟩ := hb
  refine ⟨rfl,⟨hk,rfl,hm,hm,ht,hu,ht,hu,le_rfl⟩,hn,?_,?_,?_⟩ <;> simpa using hn

theorem has_image (hb : H.setting B) (hc : H.matched B c) (F : Flux c) : ∃ q, H.image B F q := by
  let T : Survey := ⟨B,B,0⟩
  have he : H.surveyed B T := nominal hb
  have hl (σ : ℝ) (hs : |σ| = 1) : ∃ μ, H.device.lands 8 B σ F μ := by
    obtain ⟨⟨ha,hr⟩,_⟩ := Survey.surveys H.leg_fit H.leg_ratios.1 he.2.1 hs
    exact Hardware.landing_exists ha hr F hc.2.2.1
  obtain ⟨u,hu⟩ := hl 1 abs_one
  obtain ⟨v,hv⟩ := hl (-1) (by norm_num)
  let P : Camera c := ⟨T,u,v,fun _ y => y⟩
  refine ⟨P.counts H.device H.K 8 H.meter F true,P,he,hu,hv,?_,?_⟩
  · intro σ _
    exact ⟨measurable_id,fun y => by simp [P,T]⟩
  · simpa [Detector.distance] using H.meter.noise.1

theorem camera_report (hb : H.setting B) {q : H.meter.Counts} (hi : H.image B F q) :
    ∃ P : Camera c, P.report H.device H.station H.K 8 H.meter F true q := by
  obtain ⟨P,hs,hu,hv,hw,he⟩ := hi
  refine ⟨P,⟨hs.2.1,?_,?_,fun σ hσ => ⟨H.measurement hb hs σ,hw σ hσ⟩⟩,he⟩
  · rw [hs.1]
    exact hu
  rw [hs.1]
  exact hv

theorem continuous_outcome (hh : H.ready) (hb : H.setting B) (hc : H.matched B c)
    {v : Flow c} {ν : ℝ} (hv : limited v ν) (hw : Continuous v) : H.outcome B v := by
  obtain ⟨F,hF⟩ := moving_exists (placement hh hb hc).1 hv hw
  obtain ⟨q,hq⟩ := has_image hb hc F
  exact ⟨F,q,hF,hq⟩

end Fusion.Geometry.Bench
