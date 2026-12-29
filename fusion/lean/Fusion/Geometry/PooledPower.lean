module

public import Fusion.Geometry.PooledImage
public import Fusion.Transport.MergedReport
public import Fusion.Geometry.BenchImage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

theorem opposite_error {Ω : ℝ} (hΩ : 0 ≤ Ω) (z : ℝ) :
    ∃ ω, |ω| = Ω ∧ Ω ≤ |z-ω| := by
  rcases le_total 0 z with h|h
  · exact ⟨-Ω,by simp [abs_of_nonneg hΩ],le_trans (by linarith) (le_abs_self _)⟩
  exact ⟨Ω,abs_of_nonneg hΩ,le_trans (by linarith) (neg_le_abs _)⟩

namespace Rig

variable {T : Rig} {e β ω σ : ℝ} {F : Flux T.c} {P : Camera T.c}

theorem tilt (hr : T.ready) : T.c.m ∈ Ioc 0 1 := by
  rw [(Hardware.bend_sizing (matched hr)).2.2.1]
  exact ⟨hr.1.1,T.S.small.le⟩

theorem turning {Ω : ℝ} (hr : T.ready) (he : |e| = 1) (hβ : 0 ≤ β) (hω : |ω| ≤ Ω)
    (hf : T.runs e β ω F) : F.turns T.E.B.k T.E.θ e β ω Ω := by
  rw [runs,(electric_swirl hr he β ω).1] at hf
  exact ⟨he,hβ,hω,hf⟩

theorem physical_record (hr : T.ready) (he : |e| = 1) (hβ : 0 ≤ β) (ω : ℝ) :
    ∃ F P, T.runs e β ω F ∧ T.exactCamera F P := by
  obtain ⟨F,hF⟩ := (driven_flow hr he hβ ω).2.2
  obtain ⟨P,hP⟩ := exact_camera hr F
  exact ⟨F,P,hF,hP⟩

theorem pooled_power (hr : T.ready) (hw : 0 < T.c.w) {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (J : Detector) (hA : J.A = T.c.R*T.c.Q) (hj : T.D.P.R*T.D.labelError T.V ≤ J.δ)
    (hε : 0 < J.ε) : ∃ B, 0 < B ∧ ∃ q, T.pooled J B Ω q := by
  obtain ⟨B,hB,q,hq,hn,h⟩ := common_report T.c T.E.B.k T.E.θ Ω J (admissible hr)
    (tilt hr).1 (tilt hr).2 hw hΩ hA hε
  refine ⟨B,hB,q,hq,hn,?_,fun b _ g => opposite_error hΩ (g b q q)⟩
  intro e β ω he hb hw'
  have hb' := hB.le.trans hb
  refine ⟨physical_record hr he hb' ω,?_⟩
  intro F P hf hp
  refine ⟨exact_calibration hr hp hj,?_⟩
  rw [exact_counts hr hp]
  exact h e β ω he hb hw' F (turning hr he hb' hw' hf).2.2.2

end Rig

theorem pooled_report : PooledTarget := by
  refine ⟨fun _ hr hw _ hΩ => Rig.pooled_power hr hw hΩ,?_⟩
  intro H E c _ hb he hc Ω hΩ T
  have hr : T.ready :=
    ⟨H.clearance.1,H.clearance.2.1,H.clearance.2.2,he,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hc⟩
  obtain ⟨hx,hy,_,hw,_⟩ := Hardware.bend_sizing hc
  have hj : T.D.P.R*T.D.labelError T.V ≤ H.meter.δ := by
    simpa [Survey.bound] using H.measurement hb (Bench.nominal hb) 1
  have ha : H.meter.A = c.R*c.Q := by
    rw [hx,hy]
    exact sq H.R
  have hw' : 0 < T.c.w := hw.symm ▸ (show 0 < H.R/32 from div_pos H.span (by norm_num))
  obtain ⟨B,hB,q,h⟩ := Rig.pooled_power hr hw' hΩ H.meter ha hj (by change 0 < (1:ℝ)/4000; norm_num)
  refine ⟨B,hB,q,h,by simp [Bench.signal],?_⟩
  intro e β ω hs hβ hω F hf
  obtain ⟨P,hp⟩ := Rig.exact_camera hr F
  have hh := (h.2.2.1 e β ω hs hβ hω).2 F P hf hp
  have hθ : E.θ = H.θ := Rig.guide hr
  refine ⟨?_,P,?_,hp.2.2.1.1,hp.2.2.2.1,?_,hh.2⟩
  · rw [← hθ]
    exact hf
  · rw [hp.1]
    exact Bench.nominal hb
  intro σ hσ
  exact (hh.1.2.2.2 σ hσ).2

end Fusion.Geometry
