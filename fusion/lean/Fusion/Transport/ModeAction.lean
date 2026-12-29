module

public import Fusion.Transport.ModeProfile
public import Fusion.Transport.WaveGain

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}
    {q v A u y L : ℝ}

def channel (B : FlightBox) (S : Cell) (k θ z p q b r x : ℝ) :=
  Wave.response B q r b k θ p (sampleLabel S k z)
    (bentX k x (S.sourceY x),bentY k x (S.sourceY x))

theorem channel_cont (B : FlightBox) (S : Cell) (k θ z p q b r : ℝ) :
    Continuous (channel B S k θ z p q b r) :=
  (Wave.response_smooth B _ _ _ k θ p _).continuous.comp (S.bent_continuous k)

theorem channel_rate (hb : B.contains S k θ) (hx : |x-S.d| ≤ S.w+S.b)
    (z p q b r : ℝ) :
    HasDerivAt (fun v => channel B S k θ z p q b v x) (profile B S k z p (θ,q,r,b) x) r := by
  let X := bentX k x (S.sourceY x)
  let Y := bentY k x (S.sourceY x)
  obtain ⟨hl,_,hd,_⟩ := hb.2.2.2.2.2 x hx
  obtain ⟨_,h₄⟩ := hb.2.2.2.1.2.2.2 x hx
  have hx' : 0 < X := B.pad.trans_le hl
  have hz : B.l^2/2 ≤ X*Y := by
    change B.l^2/2 ≤ bentX k x (S.sourceY x)*bentY k x (S.sourceY x)
    linarith only [mul_le_mul hl hd B.pad.le hx'.le,sq_nonneg B.l]
  have hw : Wave.integral B Wave.radial (k,θ) (X,Y) = extent B 1 (pose S k) x := by
    rw [extent,pivot,Flight.axes,Dispersion.axesBox,ite_eq_left rfl,ite_eq_left rfl,
      location_eq S hb.2.2.2.1.1]
    exact (Flight.primitive_path (h₄.trans_eq hb.2.1) hz (Wave.radial (k,θ))).trans
      (Flight.radius_path B.span hx'.ne' Y)
  rw [profile_formula,location_eq S hb.2.2.2.1.1]
  have hh := ((((hasDerivAt_id' r).mul_const (Wave.integral B Wave.radial (k,θ) (X,Y))).add_const
    (b*Wave.integral B (Wave.skew B q) (k,θ) (X,Y))).const_add
      (p*(sampleLabel S k x-sampleLabel S k z))).sin.const_mul (Wave.magnitude B q (k,θ) (X,Y))
  convert hh using 1 <;> try rfl
  simp only [Wave.angleShift]
  rw [← hw]
  dsimp only [X,Y]
  ring

theorem profile_family (B : FlightBox) (S : Cell) (k θ z p q b : ℝ) :
    Continuous (Function.uncurry fun r => profile B S k z p (θ,q,r,b)) := by
  have hc : Continuous (fun w : ℝ × ℝ => ((θ,q,w.1,b),w.2)) := by fun_prop
  have h := (profile_cont B S k z p).comp hc
  simp only [Function.comp_def,Function.uncurry] at h ⊢
  exact h


theorem channel_integral (hb : B.contains S k θ) (ha : a ≤ t) (z p q b : ℝ) :
    (∫ r in a..t, sensitivity B S k z p (θ,q,r,b)) =
      S.incident (channel B S k θ z p q b t)-S.incident (channel B S k θ z p q b a) := by
  let f (r : ℝ) := profile B S k z p (θ,q,r,b)
  have hc : Continuous (Function.uncurry f) := profile_family B S k θ z p q b
  change (∫ r in a..t, S.incident (f r)) = _
  rw [incident_exchange S hc ha,← S.incident_sub (channel_cont _ _ _ _ _ _ _ _ _)
    (channel_cont _ _ _ _ _ _ _ _ _)]
  have he : Continuous (Function.uncurry fun x r : ℝ => f r x) := by
    have hi := hc.comp (show Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ) from continuous_swap)
    convert hi using 1
    exact funext fun ⟨x,y⟩ => rfl
  refine S.incident_congr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) he a t)
    ((channel_cont _ _ _ _ _ _ _ _ _).sub (channel_cont _ _ _ _ _ _ _ _ _)) ?_
  intro x hx
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => channel_rate hb hx z p q b r) ((hc.uncurry_right x).intervalIntegrable _ _)

theorem prediction_integral (hb : B.contains S k θ) (hβ : 0 < β) (hp : 0 < p)
    (hw : ω₁ ≤ ω₂) (z : ℝ) :
    (∫ r in (p*ω₁/β)..(p*ω₂/β), sensitivity B S k z p (θ,S.a^2*p^2/β,r,S.a^2*p/β)) =
      Wave.prediction S k θ β ω₂ p (sampleLabel S k z) -
        Wave.prediction S k θ β ω₁ p (sampleLabel S k z) := by
  rw [channel_integral hb (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hp.le) hβ.le)]
  exact congrArg₂ (· - ·) (Wave.wave_input hb β ω₂ p _) (Wave.wave_input hb β ω₁ p _)

end Angular

end Fusion.Transport
