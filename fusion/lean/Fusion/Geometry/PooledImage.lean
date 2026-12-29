module

public import Fusion.Geometry.IdealCamera

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

namespace Rig

variable {T : Rig} {e β ω σ : ℝ} {F : Flux T.c} {P : Camera T.c}

theorem exact_counts (hr : T.ready) (hp : T.exactCamera F P) (J : Detector) :
    P.counts T.D T.K T.V J F true = F.idealBins J := by
  have hh {r : ℝ} (ν : MeasureTheory.FiniteMeasure (Segment r)) (a : ℝ) (i : J.Channel) :
      J.bins ν (fun z => a*z.val) i = trace ν (fun x => if J.index (a*x) = i then 1 else 0) := by
    have hg := (J.bin_integral ν (t := fun z => a*z.val)
      (measurable_const.mul (g := Subtype.val) measurable_subtypeVal) (fun j => if j = i then 1 else 0)).2
    simpa [trace,mul_ite] using hg
  have h₁ := exact_bins hr abs_one J hp.2.2.1
  have h₂ := exact_bins hr (by norm_num : |(-1:ℝ)| = 1) J hp.2.2.2
  rw [Camera.counts,hp.1,hp.2.1]
  simp only [id_eq,h₁,h₂,ite_true]
  funext i
  simp only [Pi.add_apply,hh,Flux.idealBins,Flux.output]
  norm_num [oriented,add_assoc,mul_comm T.c.Q]

theorem driven_flow (hr : T.ready) (he : |e| = 1) (hb : 0 ≤ β) (ω : ℝ) :
    Continuous (T.drift e β ω) ∧ limited (T.drift e β ω) (β+|ω|) ∧ ∃ F, T.runs e β ω F := by
  unfold runs
  rw [(electric_swirl hr he β ω).1]
  exact fast_flow T.c T.E.B.k T.E.θ e β ω (admissible hr) he hb

end Rig

theorem electric_rig : ElectricRigTarget := by
  intro T hr
  constructor
  · intro e β ω he hb v
    have h := Rig.electric_swirl hr he β ω
    exact ⟨h.1,h.2,Rig.driven_flow hr he hb ω⟩
  intro F
  exact ⟨Rig.exact_camera hr F,fun _ hp J hj =>
    ⟨Rig.exact_calibration hr hp hj,Rig.exact_counts hr hp J⟩⟩

end Fusion.Geometry
