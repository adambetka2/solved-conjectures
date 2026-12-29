module

public import Fusion.Transport.WaveWindow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {C δ x y ω₁ ω₂ : ℝ}

def sample (B : FlightBox) (S : Cell) (k θ β p t ω : ℝ) (x : ℝ) :=
  response B (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) k θ p t
    (bentX k x (S.sourceY x),bentY k x (S.sourceY x))

theorem sample_cont (B : FlightBox) (S : Cell) (k θ β p t ω : ℝ) :
    Continuous (sample B S k θ β p t ω) :=
  (response_smooth B _ _ _ k θ p t).continuous.comp (S.bent_continuous k)

theorem sample_interval (hb : B.contains S k θ) (hC : 0 < C) (hc : confined B C)
    (hu : 1 ≤ β) (hp : 0 < p) (ht : coherent S k p t (cone B C))
    (ha : S.a*√β*p ≤ cone B C*β) (ho : ω₁ ≤ ω₂)
    (h₁ : |p*ω₁| ≤ cone B C*β) (h₂ : |p*ω₂| ≤ cone B C*β)
    (hx : |x-S.d| ≤ S.w+S.b) :
    let T := fun ω => sample B S k θ β p t ω x
    minimumSlope B C*p*(ω₂-ω₁) ≤ β*(T ω₂-T ω₁) ∧
    β*(T ω₂-T ω₁) ≤ maximumSlope B C*p*(ω₂-ω₁) := by
  let X := bentX k x (S.sourceY x)
  let Y := bentY k x (S.sourceY x)
  have he := zero_lt_one.trans_le hu
  obtain ⟨hl,hr,hd,hy⟩ := hb.2.2.2.2.2 x hx
  obtain ⟨h₃,h₄⟩ := hb.2.2.2.1.2.2.2 x hx
  obtain ⟨h₅,h₆,h₇⟩ := scales hb hu hp (cone_range B hC).2 ha
  have hq : S.a^2*p^2/β ∈ Set.Icc (0:ℝ) 1 := ⟨h₅,(div_le_iff₀ he).mpr h₆⟩
  obtain ⟨h₈,h₉⟩ := hc _ _ _ _ _ h₅ hq.2 (Flight.domain_mem hb h₃ h₄)
  have hx' := B.pad.trans_le hl
  have hz : B.l^2/2 ≤ X*Y := by
    change B.l^2/2 ≤ bentX k x (S.sourceY x)*bentY k x (S.sourceY x)
    linarith only [mul_le_mul hl hd B.pad.le hx'.le,sq_nonneg B.l]
  have hw : integral B radial (k,θ) (X,Y) = (B.R^2-X^2)*(1+Y^2/B.R^2)/2 :=
    (Flight.primitive_path (h₄.trans_eq hb.2.1) hz (radial (k,θ))).trans
      (Flight.radius_path B.span hx'.ne' Y)
  have hh : floorTime B ≤ integral B radial (k,θ) (X,Y) ∧
      integral B radial (k,θ) (X,Y) ≤ radius B := by
    rw [hw]
    exact Flight.wedge B.span hl (hr.trans_eq hb.1) hd (hy.trans_eq hb.2.1)
  exact short_interval hC hh.1 hh.2 h₉ h₈ (ht x hx) hq h₇ hp he ho h₁ h₂

theorem gain_interval (hb : B.contains S k θ) (hC : 0 < C) (hc : confined B C)
    (hu : 1 ≤ β) (hp : 0 < p) (ht : coherent S k p t (cone B C))
    (ha : S.a*√β*p ≤ cone B C*β) (ho : ω₁ ≤ ω₂)
    (h₁ : |p*ω₁| ≤ cone B C*β) (h₂ : |p*ω₂| ≤ cone B C*β) :
    let T := fun ω => prediction S k θ β ω p t
    minimumSlope B C*p*(ω₂-ω₁) ≤ β*(T ω₂-T ω₁) ∧
    β*(T ω₂-T ω₁) ≤ maximumSlope B C*p*(ω₂-ω₁) := by
  let f := sample B S k θ β p t
  have hf (ω : ℝ) : Continuous (f ω) := sample_cont _ _ _ _ _ _ _ _
  have hg := continuous_const (y := β) |>.mul ((hf ω₂).sub (hf ω₁))
  have he (ω : ℝ) : prediction S k θ β ω p t = S.incident (f ω) :=
    (wave_input hb β ω p t).symm
  have hi (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) := sample_interval hb hC hc hu hp ht ha ho h₁ h₂ hx
  dsimp only
  rw [he,he,← S.incident_sub (hf ω₂) (hf ω₁),← S.incident_scale]
  exact ⟨S.incident_floor hg (fun x hx => (hi x hx).1),
    (S.incident_compare hg continuous_const (fun x hx => (hi x hx).2)).trans_eq (S.incident_const _)⟩

end Wave

end Fusion.Transport
