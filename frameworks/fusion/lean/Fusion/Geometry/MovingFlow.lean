module

public import Fusion.Geometry.MovingPeak
public import Fusion.Geometry.SpotScale
public import Fusion.Geometry.IncidentPad
public import Fusion.Transport.DriftBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Island

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ζ ν l s C : ℝ} {c : Cell}

theorem still_driven (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) {ha : 0 < a} {F : Flux c}
    (hf : D.sourceFlow S X k ξ u a ha c F) :
    D.driven S X k ξ u ν a ha ζ c F ∧ F.movingSteady k (D.coefficient S) 0 := by
  have hh : F.movingSteady k (D.coefficient S) 0 := by
    intro w hw
    have hz : moving k (D.coefficient S) (0 : Flow c) w = generator k (D.coefficient S) w := by
      funext z
      simp [moving,advection]
    rw [hz]
    exact hf.2 w hw
  refine ⟨⟨hf.1,0,⟨hν,?_⟩,⟨hζ,?_⟩,hh⟩,hh⟩
  · intro z
    change (0:ℝ)^2+0^2 ≤ _
    norm_num
    positivity
  · intro z
    simp only [across,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,abs_zero]
    positivity

theorem operating_flow (hr : D.peakRange S X K V) (hν : 0 ≤ ν)
    (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I) :
    D.operating S X K V k ξ u ν := by
  intro a ha ζ hζ
  obtain ⟨c,F,hf⟩ := (peak_flow hr hk hξ hu a ha).1
  refine ⟨⟨c,F,still_driven hν hζ hf⟩,?_,?_⟩
  · intro c hc v hv _ hcont
    exact moving_exists (flow_admissible hr hk hξ hu hc).1 hv hcont
  · rintro c F ⟨hc,v,_,_,hv⟩
    exact ⟨Flux.moving_total hv,fun _ hσ _ hh => resolve_landing hr hk hξ hu F hc.2.2.1 hσ hh⟩

theorem shear_cell (hr : D.peakRange S X K V) (hl : D.sheltered S X K l)
    (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I)
    {ha : 0 < a} {F : Flux c} (hf : D.driven S X k ξ u ν a ha ζ c F) :
    ∃ v, F.shelteredFlow k (D.coefficient S) (D.coefficient S) ν l ζ v := by
  obtain ⟨hc,v,hv,ht,hs⟩ := hf
  have hp : (D.narrow a ha).sheltered S X K l := hl
  exact ⟨v,(flow_admissible hr hk hξ hu hc).1,le_rfl,fun _ hx => pad_position hp hk hξ hu hc hx,
    hv,ht,hs⟩

theorem cross_width (hζ : 0 ≤ ζ) (a R m : ℝ) (hr : 0 ≤ R) :
    layer a m + R*ζ ≤ layer (a + R*ζ) m := by
  have ht : 1 ≤ √(1+m^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg m])
  rw [layer,layer,add_mul]
  exact add_le_add_right (le_mul_of_one_le_right (mul_nonneg hr hζ) ht) _

end Fusion.Geometry.Hardware
