module

public import Fusion.Transport.AngularCarrier

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

open Dispersion

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

def projection (B : FlightBox) (S : Cell) (k e r : ℝ) (i : Knob) (p t : ℝ) :=
  mixed (track B S k e r) (axial B e (i,pose S k)) (side B e (i,pose S k)) p (-p*t)

theorem projection_cont (B : FlightBox) (S : Cell) (k e r : ℝ) (i : Knob) (p t : ℝ) :
    Continuous (projection B S k e r i p t) := by
  have hc := (track_smooth B S k e r).continuous
  have hf := (fiber (n := 2) (axial_smooth B e) (i,pose S k)).continuous
  have hg := (fiber (n := 2) (side_smooth B e) (i,pose S k)).continuous
  unfold projection mixed
  fun_prop

theorem projection_point (h : Tuned B M F k θ e β ω p) (t r τ : ℝ)
    (ht : τ = p*(e*ω)/β-p*r) (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :
    let i := knob k θ S.a β (e*ω) p τ
    Dispersion.signal B k θ S.a e β ω p t (location (pose S k) x) =
      projection B S k e r i p t x := by
  let z := pivot e (pose S k) x
  let w := mode k θ S.a β (e*ω) p
  let q := track B S k e r
  let i := knob k θ S.a β (e*ω) p τ
  have hi : z.1*z.2 = sampleLabel S k x := by
    unfold z pivot
    rw [axes_label,location_eq S h.box.2.2.2.1.1]
    rfl
  have hv : duration (axesBox B e) z = extent B e (pose S k) x := by
    obtain ⟨hl,_,hr,_⟩ := h.box.2.2.2.2.2 x hx
    have hh := pad_product B.pad hl hr
    change 2*(B.l^2/2) ≤ sampleLabel S k x at hh
    apply Dispersion.restrict_eq
    rw [hi,axes_pad]
    linarith only [hh,sq_nonneg B.l]
  have ha : Dispersion.phase (axesBox B e) w (p*(e*ω)/β) (1/√β) p t z =
      p*q x+(-p*t)+angle B e (i,pose S k) x := by
    rw [Dispersion.phase,hi,hv]
    dsimp only [angle,i,knob,q,track]
    unfold z w
    rw [ht]
    ring
  change exp (-damping (axesBox B e) w z)*sin (Dispersion.phase (axesBox B e) w (p*(e*ω)/β) (1/√β) p t z) =
    (envelope B e (i,pose S k) x * cos (angle B e (i,pose S k) x)) * sin (p*q x+ -p*t) +
      (envelope B e (i,pose S k) x * sin (angle B e (i,pose S k) x)) * cos (p*q x+ -p*t)
  rw [ha,sin_add]
  change envelope B e (i,pose S k) x * _ = _
  ring

theorem projection_mean (h : Tuned B M F k θ e β ω p) (t r τ : ℝ)
    (ht : τ = p*(e*ω)/β-p*r) :
    prediction S k θ e β ω p t =
      S.incident (projection B S k e r (knob k θ S.a β (e*ω) p τ) p t) := by
  rw [← h.input]
  have hc := (signal_smooth B k θ S.a e β ω p t).continuous.comp (S.bent_continuous k)
  apply S.incident_congr hc (projection_cont _ _ _ _ _ _ _ _)
  intro x hx
  have he := projection_point h t r τ ht x hx
  rw [location_eq S h.box.2.2.2.1.1] at he
  exact he

theorem knob_mem (h : Tuned B M F k θ e β ω p) (ht : |t| ≤ 1) :
    knob k θ S.a β (e*ω) p t ∈ settings B e M :=
  ⟨h.freq.mode_mem,⟨one_div_nonneg.mpr (sqrt_nonneg _),
    (one_div_le_one_div_of_le one_pos (one_le_sqrt.mpr h.freq.fast)).trans_eq one_div_one⟩,abs_le.mp ht⟩

end Angular

end Fusion.Transport
