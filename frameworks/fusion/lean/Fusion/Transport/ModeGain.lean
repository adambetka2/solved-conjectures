module

public import Fusion.Transport.ModeBounds
public import Fusion.Transport.WaveBound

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

theorem ModeControl.respond (h : ModeControl B S k m₀ C)
    (hb : B.contains S k θ) (hc : 0 < C) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d)
    (hp : 0 < P) (ht : tuned B S k z (u^2) d P p)
    (ha : ∀ (F : Flux S) (d : Flight.DriveRange) (v : Flow S) (p t : ℝ),
      d.valid → d.e = 1 → 1 ≤ d.β → |d.ω| ≤ B.Ω → d.fits k θ v → F.movingSteady k θ v →
      S.a^2*p^2 ≤ 1*d.β → |p*d.ω| ≤ 1*d.β →
      d.β*|F.wave p t-Wave.prediction S k θ d.β d.ω p t| ≤ A*(1+d.ν+|p| *d.ζ)) :
    responseLaw B S k θ z (tolerance B m₀ C u d) (d/2) (max (slopeCost B m₀ C/u) A) P p := by
  intro β ω₁ ω₂ hβ hx hw hu₁ hu₂ h₁ h₂ t D W
  have he := ht.positive hu hp
  have hβ' := zero_lt_one.trans_le hβ
  have hh := ht.scales hu hp hx h₁
  have hj := (ht.scales hu hp hx h₂).2
  have hδ := (tolerance_range B h.track.tilt hc hu hd).2.1
  obtain ⟨hl,hr⟩ := h.prediction hb hc hu hu' hd hp ht hβ hx hw h₁ h₂
  have hn := fold_pos S.w P
  have hD : 0 ≤ D := mul_nonneg (by positivity) (sub_nonneg.mpr hw)
  have hc' := le_max_left (slopeCost B m₀ C/u) A
  have hr' := hr.trans (mul_le_mul_of_nonneg_right hc' hD)
  refine ⟨hl,hr',?_⟩
  intro ν₁ ν₂ ζ₁ ζ₂ v₁ v₂ F₁ F₂ hn₁ hn₂ hz₁ hz₂ hf₁ hf₂ hs₁ hs₂ U
  have hy := (Wave.scales hb hβ he hδ hh.1).2.1
  have hk := mul_le_mul_of_nonneg_right hδ hβ'.le
  have hfg (F : Flux S) (v : Flow S) {ω ν ζ : ℝ} (hn : 0 ≤ ν) (hz : 0 ≤ ζ) (ho : |ω| ≤ B.Ω)
      (hf : (Flight.DriveRange.mk 1 β ω ν ζ).fits k θ v) (hs : F.movingSteady k θ v)
      (hm : |p*ω| ≤ 1*β) :
      |β*(F.wave p t-W ω)| ≤ max (slopeCost B m₀ C/u) A*(1+ν+p*ζ) := by
    have hg := ha F ⟨1,β,ω,ν,ζ⟩ v p t ⟨abs_one,hβ'.le,hn,hz⟩ rfl hβ ho hf hs hy hm
    rw [abs_mul,abs_of_pos hβ']
    rw [abs_of_pos he] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by dsimp; positivity))
  obtain ⟨hl₁,hr₁⟩ := abs_le.mp (hfg F₁ v₁ hn₁ hz₁ hu₁ hf₁ hs₁ (hh.2.trans hk))
  obtain ⟨hl₂,hr₂⟩ := abs_le.mp (hfg F₂ v₂ hn₂ hz₂ hu₂ hf₂ hs₂ (hj.trans hk))
  dsimp only [U,D,W,t] at *
  constructor
  · linarith only [hl,hl₂,hr₁]
  · linarith only [hr',hr₂,hl₁]

end Angular

end Fusion.Transport
