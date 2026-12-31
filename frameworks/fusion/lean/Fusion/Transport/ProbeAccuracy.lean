module

public import Fusion.Transport.ProbeInverse
public import Fusion.Transport.WaveSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

variable {B : FlightBox} {S : Cell} {E : Experiment} {F : Flux S}
    {k θ δ D ω ω₀ j p t h a x y u I : ℝ} {n : ℕ}

namespace Experiment

variable {T : Table S}

variable {A c : ℝ}

structure Calibrated (B : FlightBox) (δ c A : ℝ) : Prop where
  range : 0 < δ
  width : δ ≤ 1
  gain : 0 < c
  charge : 0 < A
  monotone : ∀ (E : Experiment) (S : Cell) (k θ D : ℝ) (n : ℕ), E.valid B →
    B.contains S k θ → 0 < D → feed S k E.t E.h → E.resolved S k θ δ D c n
  price : ∀ (E : Experiment) (S : Cell) (k θ D : ℝ) (n : ℕ) (ω j y : ℝ), E.valid B →
    B.contains S k θ → 0 < D → |ω+j| ≤ E.radius S.a D n →
    let p := E.frequency S.a δ D n
    E.possible S k θ ω j p y →
    E.β*|y-Wave.prediction S k θ E.β (ω+j) p E.t| ≤ E.tolerance A p

theorem drive_bounds (hd : E.valid B) (ha : 0 < a) (hD : 0 < D) (hδ : 0 < δ)
    (hu : |u| ≤ E.radius a D n) : |u| ≤ B.Ω ∧ |E.frequency a δ D n*u| ≤ δ*E.β := by
  have he := (radius_bounds hd ha hD n).2.1
  have hp := frequency_bounds hd ha hδ D n
  refine ⟨hu.trans (he.trans (by linarith only [hd.2.1,hd.2.2.1])),?_⟩
  rw [abs_mul,abs_of_pos hp.1]
  exact (mul_le_mul_of_nonneg_left hu hp.1.le).trans hp.2.2.1

theorem calibration (B : FlightBox) : ∃ δ c A : ℝ, Calibrated B δ c A := by
  obtain ⟨δ,c,_,hδ,hl,hc,_,hs⟩ := wave_slope B
  obtain ⟨A,hA,hp⟩ := rough_wave B 1 zero_le_one
  refine ⟨δ,c,A,hδ,hl,hc,hA,?_,?_⟩
  · intro E S k θ D n hd hb hD hf u v hu hv he
    have hr := frequency_bounds hd S.layer hδ D n
    have h₁ := drive_bounds hd S.layer hD hδ hu
    have h₂ := drive_bounds hd S.layer hD hδ hv
    have hh : Wave.coherent S k (E.frequency S.a δ D n) E.t δ := by
      intro x hx
      rw [abs_mul,abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left (hf x hx) hr.1.le).trans hr.2.2.2.2
    exact (hs S k θ E.β _ E.t u v hb hd.1 hr.1 hh hr.2.2.2.1 he h₁.1 h₂.1 h₁.2 h₂.2).1
  intro E S k θ D n ω j y hd hb hD hu p hy
  obtain ⟨v,F,hv,hf,hg⟩ := hy
  have hr := frequency_bounds hd S.layer hδ D n
  have hn := drive_bounds hd S.layer hD hδ hu
  have hm := (Wave.scales hb hd.1 hr.1 hl hr.2.2.2.1).2.1
  have hh := hp S F k θ (E.field 1 (ω+j)) v p E.t hb (hd.field abs_one _) rfl hd.1 hn.1 hv hf
    hm (hn.2.trans (mul_le_mul_of_nonneg_right hl hd.fast.le))
  change E.β*|F.wave p E.t-Wave.prediction S k θ E.β (ω+j) p E.t| ≤ A*(1+E.ν+|p| *E.ζ) at hh
  have h₀ : 0 < p := hr.1
  rw [abs_of_pos h₀] at hg hh
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (F.wave p E.t) _) hd.fast.le).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hg hd.fast.le) hh

end Experiment

end Probe

end Fusion.Transport
