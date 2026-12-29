module

public import Fusion.Transport.WaveReading

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

variable {A : ℝ}

def nominal (β ω : ℝ) : Flight.DriveRange := ⟨1,β,ω,0,0⟩

theorem nominal_valid (hb : 0 ≤ β) (ω : ℝ) : (nominal β ω).valid :=
  ⟨abs_one,hb,le_rfl,le_rfl⟩

theorem nominal_active (hb : B.contains S k θ) (hw : |ω| ≤ B.Ω) (hp : 0 ≤ β)
    (hf : F.movingSteady k θ (swirl S k θ 1 β ω))
    (hr : 2*rapidFloor B.R B.Q B.Θ B.K ≤ β) :
    Active B F k θ (nominal β ω) (swirl S k θ 1 β ω) :=
  ⟨hb,nominal_valid hp ω,hw,(nominal_valid hp ω).nominal S k θ,hf,by simpa [nominal],hr⟩

def refined (B : FlightBox) (A : ℝ) := 2*A+2*slowCap B*streamCap B

theorem slow_pos (B : FlightBox) : 0 < slowCap B := by
  have := B.drive
  unfold slowCap
  positivity

theorem refined_pos (B : FlightBox) (hA : 0 < A) : 0 < refined B A := by
  have := slow_pos B
  have := cap_pos B
  unfold refined
  positivity

theorem low_frequency (hA : 0 < A) (h : rapid B M A) (a : Active B F k θ d v)
    (hu : 1 ≤ d.β) (ha : S.a^2*p^2 ≤ M*d.β) (hr : |p*d.ω| ≤ M*d.β)
    (hp : |p| ≤ 1) (t : ℝ) :
    d.β*|F.wave p t-prediction S k θ d.β d.ω p t| ≤ refined B A*(1+d.ν+|p| *d.ζ) := by
  obtain ⟨G,hg⟩ := (fast_flow S k θ 1 d.β d.ω a.adm abs_one a.positive.le).2.2
  have h₀ := nominal_active a.box a.drive a.positive.le hg a.fast
  have h₁ := h S G k θ _ _ p t h₀ rfl hu ha hr
  have h₂ := small_frequency h₀ hp t
  simp only [burden,nominal,mul_zero,add_zero,mul_one] at h₁ h₂
  have h₃ := small_frequency a hp t
  have h₄ := mul_le_mul_of_nonneg_left (abs_sub_le (F.wave p t)
    (incidentSine S k p t) (prediction S k θ d.β d.ω p t)) a.positive.le
  have h₅ := mul_le_mul_of_nonneg_left (abs_sub_le (incidentSine S k p t)
    (G.wave p t) (prediction S k θ d.β d.ω p t)) a.positive.le
  rw [abs_sub_comm (incidentSine S k p t) (G.wave p t)] at h₅
  have hu₀ := a.valid.2.2.1
  have hw₀ := a.valid.2.2.2
  have hc := mul_pos (slow_pos B) (cap_pos B)
  unfold refined
  linarith only [h₁,h₂,h₃,h₄,h₅,
    mul_nonneg (by positivity : 0 ≤ 2*A+2*(slowCap B*streamCap B)) hu₀,
    mul_nonneg (by positivity : 0 ≤ 2*A+slowCap B*streamCap B)
      (by positivity : 0 ≤ |p| *d.ζ)]

theorem active_bound (hA : 0 < A) (h : rapid B M A) (a : Active B F k θ d v)
    (hs : d.e = 1) (hu : 1 ≤ d.β) (ha : S.a^2*p^2 ≤ M*d.β) (hr : |p*d.ω| ≤ M*d.β) (t : ℝ) :
    d.β*|F.wave p t-prediction S k θ d.β d.ω p t| ≤ refined B A*(1+d.ν+|p| *d.ζ) := by
  rcases le_total |p| 1 with hp|hp
  · exact low_frequency hA h a hu ha hr hp t
  have hi := a.valid.2.2.1
  have hw := a.valid.2.2.2
  have hl : burden d p ≤ 2*(1+d.ν+|p| *d.ζ) := by
    unfold burden
    linarith only [hi,mul_le_mul_of_nonneg_right hp hw]
  have hc := mul_pos (slow_pos B) (cap_pos B)
  refine (h S F k θ d v p t a hs hu ha hr).trans
    ((mul_le_mul_of_nonneg_left hl hA.le).trans ?_)
  rw [← mul_assoc,mul_comm A 2]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
    have := cap_pos B; have := slow_pos B; positivity)) (by positivity)

end Wave

end Fusion.Transport
