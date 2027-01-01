module

public import Fusion.Transport.RoughWave
public import Fusion.Geometry.FieldTolerance
public import Fusion.Geometry.FlightError

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ : ℝ} {d : Flight.DriveRange} {v : Flow S}

structure Active (B : FlightBox) {S : Cell} (F : Flux S) (k θ : ℝ) (d : Flight.DriveRange)
    (v : Flow S) : Prop where
  box : B.contains S k θ
  valid : d.valid
  drive : |d.ω| ≤ B.Ω
  fits : d.fits k θ v
  steady : F.movingSteady k θ v
  slack : 2*d.ν ≤ d.β
  fast : 2*rapidFloor B.R B.Q B.Θ B.K ≤ d.β

def streamCap (B : FlightBox) := 4*(B.R^2+B.Q^2)/gainFloor B.R B.Q B.Θ

theorem cap_pos (B : FlightBox) : 0 < streamCap B :=
  div_pos (by have := B.span; positivity) (gain_floor_pos B.R B.Q B.guide)

namespace Active

variable (a : Active B F k θ d v)

include a

theorem adm : Island.admissible S k θ := a.box.2.2.2.1

theorem positive : 0 < d.β :=
  (mul_pos (by norm_num) (rapid_floor_pos _ _ _ B.guide)).trans_le a.fast

theorem witness (z : Rect S) :
    ∃ b w, d.β/2 ≤ b ∧ |b-d.β| ≤ d.ν ∧ |w-d.ω| ≤ d.ζ ∧
      ∀ u, moving k θ v u z = moving k θ (swirl S k θ d.e b w) u z := by
  obtain ⟨b,w,hb,hw,hv⟩ := a.fits z
  refine ⟨b,w,by linarith only [(abs_le.mp hb).1,a.slack],hb,hw,fun u => ?_⟩
  rw [moving,moving,advection,advection,hv]

theorem stream_decay (z : Rect S) :
    moving k θ v (stream S d.e) z ≤
      -(d.β*gainFloor B.R B.Q B.Θ/2)*(z.1.val^2+z.2.val^2) := by
  obtain ⟨b,w,hb,_,_,hv⟩ := a.witness z
  have hc := gain_floor_pos B.R B.Q B.guide
  have hs : streamCost B.R B.Q B.K ≤ d.β/2*gainFloor B.R B.Q B.Θ := by
    apply (div_le_iff₀ hc).mp
    change rapidFloor B.R B.Q B.Θ B.K ≤ d.β/2
    linarith only [a.fast]
  have hh := stream_bound a.adm a.box.2.2.2.2.1 a.box.2.2.1 a.valid.1
    ((half_pos a.positive).le.trans hb) w z
  rw [hv]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [a.box.1,a.box.2.1]
  linarith only [hs,mul_le_mul_of_nonneg_right hb hc.le]

theorem weighted : d.β*F.weighted ≤ streamCap B := by
  have hr := stream_regular S d.e
  obtain ⟨hi,he⟩ := a.steady _ hr
  have ho := F.output_compare (continuous_const (y := 0)) hr.continuous
    fun _ _ hx hy => (stream_range a.valid.1 hx hy).1
  rw [F.moving_const a.steady,he] at ho
  have h₁ : bentInput S k (fun x y => stream S d.e (x,y)) ≤ 2*S.diameterSq := by
    refine (S.incident_compare (hr.continuous.comp (S.bent_continuous k))
      (continuous_const (y := 2*S.diameterSq)) ?_).trans_eq (S.incident_const _)
    intro x hx
    obtain ⟨hl,hu⟩ := a.adm.2.2.2 x hx
    exact (stream_range a.valid.1 hl hu).2
  have h₂ := integral_mono hi (F.weighted_integrable.const_mul _) a.stream_decay
  rw [integral_const_mul] at h₂
  change _ ≤ -(d.β*gainFloor B.R B.Q B.Θ/2)*F.weighted at h₂
  rw [Cell.diameterSq,a.box.1,a.box.2.1] at h₁
  rw [streamCap,le_div_iff₀ (gain_floor_pos B.R B.Q B.guide)]
  linarith only [ho,h₁,h₂]

end Active

end Wave

end Fusion.Transport
