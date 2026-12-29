module

public import Fusion.Geometry.ThermalShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

variable {B : FlightBox} {C k θ : ℝ}

def driftCost (B : FlightBox) : ℝ :=
  (B.Ω + 4*(1/2/(B.R+B.Q))^2*B.K^2)/(2*(B.R*B.Q))

def layerCost (B : FlightBox) (C : ℝ) : ℝ :=
  1/(2*B.R)+B.R*C/(8*(B.R*B.Q)^2)

theorem drift_nonneg (B : FlightBox) : 0 ≤ driftCost B := by
  have := B.span
  have := B.depth
  have := B.drive
  unfold driftCost
  positivity

theorem layer_positive (B : FlightBox) (hc : 0 < C) : 0 < layerCost B C := by
  have := B.span
  unfold layerCost
  positivity

theorem advective_le (hb : B.contains c k θ) (hw : |ω| ≤ B.Ω) :
    advective c k ω ≤ driftCost B := by
  obtain ⟨hr,hq,h₀,ha,_,_⟩ := hb
  have hk := (le_div_iff₀ (add_pos c.span c.depth)).mpr ha.2.1
  have hl := c.layer
  have h := ha.1
  have := c.span
  have := c.depth
  unfold advective driftCost
  rw [←hr,←hq]
  gcongr

theorem resolve_cost {F : Flux c} (hb : B.contains c k θ) (hw : |ω| ≤ B.Ω)
    (hβ : 0 < β) (hm : β*F.weighted ≤ C) :
    let d := c.a/(B.R*√β)
    0 < d ∧ d/2 + price c k ω d * F.weighted ≤
      driftCost B*C/β + layerCost B C*(c.a/√β) := by
  intro d
  have hr := B.span
  have hq := B.depth
  have ha := c.layer
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  have he : F.weighted ≤ C/β := (le_div_iff₀' hβ).mpr hm
  have hp : price c k ω d ≤ driftCost B + c.a^2/(8*(B.R*B.Q)^2*d) := by
    have := advective_le hb hw
    rw [←hb.1,←hb.2.1]
    exact add_le_add_left this _
  refine ⟨hd,(add_le_add le_rfl (mul_le_mul hp he hn
    (add_nonneg (drift_nonneg B) (by positivity)))).trans_eq ?_⟩
  have hs := Real.sqrt_pos.mpr hβ
  unfold layerCost d
  field_simp
  linear_combination 2*c.a*C * Real.sq_sqrt hβ.le

theorem thermal_budget {D L : ℝ} (hb : B.contains T.c T.E.B.k T.E.θ)
    (hw : |ω| ≤ B.Ω) (hβ : 0 < β) (hm : β*F.weighted ≤ C)
    (hp : 0 ≤ ρ) (ht : ledger F μ r T.E.B.k β ω ρ)
    (hl : (1-load F.plus)/4 ≤ D/β)
    (hd : D + driftCost B*C ≤ L) (hx : layerCost B C ≤ L) :
    ∀ t ∈ Icc (0:ℝ) 1, |temperature μ r t - ambient T.c T.E.B.k t| ≤
      ρ/β+L*(1/β+T.c.a/√β) := by
  intro t hh
  obtain ⟨_,_,_,ha,_,_,hf⟩ := ht
  obtain ⟨hd',he⟩ := resolve_cost hb hw hβ hm
  have hq := (hf t hh).2.2 _ hd'
  have hu := mul_le_of_le_one_right (by positivity : 0 ≤ ρ/β) ha
  have hv := div_le_div_of_nonneg_right hd hβ.le
  have := T.c.layer
  have hy := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ T.c.a/√β)
  rw [add_div] at hv
  rw [mul_add,mul_one_div]
  linarith only [hq,he,hu,hl,hv,hy]

end Fusion.Geometry.Strip
