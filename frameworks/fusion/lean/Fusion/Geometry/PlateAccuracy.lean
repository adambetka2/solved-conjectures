module

public import Fusion.Geometry.PlateSpeeds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}
variable {L U κ m R : ℝ}

def distanceCost (B : FlightBox) (α E : ℝ) :=
  E*(1+B.R*√(1+30*B.R^2))/α^2

theorem distance_pos (B : FlightBox) (ha : 0 < α) (he : 0 < E) :
    0 < distanceCost B α E := by
  have := B.span
  unfold distanceCost
  positivity

theorem box_eq (hr : 0 < R) (hΩ : 0 ≤ Ω) (h : O.H.R = R) :
    O.box Ω hΩ = bounds R Ω hr hΩ := by
  subst R
  rfl

variable (p : tuning B α L U E κ m K β₀ w₀) (e : O.eligible B.R α K β₀ w₀ β γ r)

include p e

theorem tuning.short_scale (hB : O.box B.Ω B.drive = B) : O.scattering β ≤ m := by
  have hb := p.base e
  have hm := p.short
  have ht : O.thickness ≤ B.K := by rw [← hB]; exact O.size.1
  have hh : B.K/m ≤ √β := Real.le_sqrt_of_sq_le (p.blur.trans e.speed)
  rw [scattering,div_le_iff₀ (by positivity),mul_comm]
  exact ht.trans ((div_le_iff₀ hm).mp hh)

theorem tuning.square : α^2 ≤ β*(O.scattering β)^2 := by
  have hb := p.base e
  rw [scattering,div_pow,sq_sqrt hb.le,mul_div_cancel₀ _ hb.ne']
  exact pow_le_pow_left₀ p.thick.le e.depth 2

theorem tuning.peak_charge (hB : O.box B.Ω B.drive = B) :
    E/β ≤ L/16*O.peakRate (O.scattering β) := by
  have hb := p.base e
  have hs := p.base_scale e
  have hw := (pow_le_pow_left₀ O.smear e.width 2).trans p.width
  rw [peakRate,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (p.short_scale e hB) hw) p.charge.le,
    p.absorb,mul_le_mul_of_nonneg_left (p.square e) p.lower.le]

theorem tuning.near_charge (hB : O.box B.Ω B.drive = B)
    (hv : O.crest j-v ∈ Icc 0 (O.w^2/64)) :
    E/β ≤ L/8*O.spotRate (O.scattering β) |O.crest j-v| := by
  have hh : |O.crest j-v| ≤ O.w^2 := by rw [abs_of_nonneg hv.1]; linarith only [hv.2,sq_nonneg O.w]
  linarith only [p.peak_charge e hB,
    mul_le_mul_of_nonneg_left (O.spot_near (p.base_scale e) hh) p.lower.le]

theorem tuning.full_charge (hB : O.box B.Ω B.drive = B) (hj : j ∈ Icc O.lo O.hi)
    (hy : y ∈ O.extent) :
    E/β ≤ distanceCost B α E*O.spotRate (O.scattering β) (O.gap j y) := by
  have hb := p.base e
  have hs := p.base_scale e
  have ht := p.thick
  have he := p.charge
  have hr := B.span
  have hw := O.smear
  have hu := (p.short_scale e hB).trans p.light
  have hh := gap_bound hj hy
  rw [e.span] at hh
  have ha := O.narrow_grade
  rw [e.span] at ha
  have hv : O.scattering β+O.w*√(O.scattering β+O.gap j y) ≤ 1+B.R*√(1+30*B.R^2) := by
    gcongr
    linarith
  rw [distanceCost,spotRate,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ E*α^2),
    mul_le_mul_of_nonneg_left (p.square e) (by positivity : 0 ≤ E*(1+B.R*√(1+30*B.R^2)))]

theorem tuning.sample_of_trace (hB : O.box B.Ω B.drive = B)
    (hj : j ∈ O.band r) (hc : O.matched j c) (hV : β ≤ V)
    (hw : |ω| ≤ B.Ω) (hg : O.traceAt j V ω (1/β) g H) :
    ∃ (F : Flux c) (μ : Landing c), O.sample B j β V ω c F μ g ∧ H = heat μ g := by
  obtain ⟨hm,c',hc',F,hf,μ,hμ,rfl⟩ := hg
  have he := same_cell hc hc'
  subst c'
  have hn := e.pose
  rw [← e.span] at hn
  have ha : O.centered j c := ⟨hc,e.wet,band_width hn hj⟩
  have hl := ha.launch B.drive
  rw [hB] at hl
  have h := (p.base e).le.trans hV
  refine ⟨F,μ,⟨ha,hl,Rig.turning (ready ha.mem hc) abs_one h hw hf,
    p.interval.trans e.speed,hV,e.contact.trans_eq e.span.symm,hμ,hm,?_⟩,rfl⟩
  rw [(geometry hc).2.2.1]
  exact p.dominate e hV hw

end Fusion.Geometry.Optic
