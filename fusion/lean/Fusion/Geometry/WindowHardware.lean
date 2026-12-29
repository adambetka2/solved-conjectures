module

public import Fusion.Geometry.FinitePilot
public import Fusion.Geometry.StripGrade
public import Fusion.Geometry.SwirlDrive
public import Fusion.Geometry.BenchImage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

variable {H : Bench} {E : Drive}

theorem qualified_drive (H : Bench) (G C κ : ℝ) (hg : 0 < G) (hc : 0 < C) (hk : 0 < κ) :
    ∃ E : Drive, qualified H E ∧ E.G = G ∧ E.C = C ∧ E.κ = κ := by
  let B : Magnet := ⟨H.K,H.station.M,H.R/5,0,0⟩
  let E : Drive := ⟨B,H.ℓ,G,C,κ,H.guide,hg,hc,hk⟩
  have hp := H.span
  have hb : H.setting B := by
    refine ⟨⟨by unfold B Bench.K; dsimp; positivity,le_rfl⟩,rfl,
      ⟨(abs_of_nonneg H.station.nonneg).le,?_,?_⟩,?_⟩
    · change |H.R/5| ≤ 4*H.R/15+H.R/100
      rw [abs_of_pos (by positivity)]
      linarith
    · simpa [B] using H.station.tangent
    simpa [B] using H.station.reach
  exact ⟨E,⟨hb,rfl,le_rfl⟩,rfl,rfl,rfl⟩

theorem positive_feed (he : qualified H E) (hc : H.matched E.B c)
    (x : ℝ) (hx : |x-c.d| ≤ c.w+c.b) : c.R/6 ≤ bentX E.B.k x (c.sourceY x) := by
  obtain ⟨⟨hk,_,hs,hu⟩,_,ha⟩ := he
  have hb := (abs_le.mp (Hardware.input_bend hc hk hx)).1
  have hz := (abs_le.mp hs.2.2).1
  have hp := H.span
  have hh : H.device.distortion H.K = H.R/3750 := by
    change (1/(50*H.R))^2*(H.R+H.R)^3/12 = H.R/3750
    field_simp
    ring
  rw [hh] at hb
  obtain ⟨_,hr,_,_,hb',hw,hd,_⟩ := hc
  change c.R = H.R at hr
  change c.w = H.R/32 at hw
  change c.b = 3*H.R/32 at hb'
  change c.d = E.B.A+(13*H.R/30+E.B.Z)*(1/4)-E.B.u at hd
  change -(H.R/100) ≤ E.B.Z at hz
  have hu' : E.B.u ≤ H.R/100 := (abs_le.mp hu).2
  rw [bentX,hr]
  linarith only [ha,hb,hp,hz,hu',hd,(abs_le.mp hx).1,hw,hb']

theorem ready_bench (hh : H.ready) (he : qualified H E) (hc : H.matched E.B c) :
    eligible ⟨H.device,H.station,H.K,8,E,c⟩ := by
  let T : Rig := ⟨H.device,H.station,H.K,8,E,c⟩
  have h := he.1
  have ht : T.ready :=
    ⟨H.clearance.1,H.clearance.2.1,H.clearance.2.2,he.2.1,h.1,h.2.1,h.2.2.1,h.2.2.2,hc⟩
  have hg : E.θ = H.θ := Rig.guide ht
  refine ⟨ht,?_,positive_feed he hc⟩
  change c.reversalRange E.B.k E.θ
  rw [hg]
  exact (Bench.placement hh h hc).2.1

end Fusion.Geometry.Deployment
