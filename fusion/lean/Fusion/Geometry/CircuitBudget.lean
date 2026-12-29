module

public import Fusion.Geometry.ThermalBudget
public import Fusion.Geometry.FlightLaw
public import Fusion.Transport.ReceiverLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

variable {B : FlightBox} {C D : ℝ}

theorem sensitivity_pos (hb : B.contains T.c T.E.B.k T.E.θ) : 0 < response T := by
  have hh := (smooth_response.2 B T.c _ _ hb).1
  have hs := B.span
  have hl := B.pad
  exact div_pos (lt_of_lt_of_le (by positivity) hh)
    (mul_pos (by norm_num) (mul_pos T.c.span T.c.depth))

theorem center_error (hb : B.contains T.c T.E.B.k T.E.θ) (hβ : 0 < β)
    (h : β*|β*Flight.signal F T.E.B.k id -
      (ω*Flight.sensitivity T.c T.E.B.k id+T.c.a^2*Flight.bias T.c T.E.B.k T.E.θ id)| ≤ C) :
    |part (T.c.R*T.c.Q) F.labelMoment - center T β ω| ≤ (C/(2*(B.R*B.Q)))/β^2 := by
  let D := Flight.sensitivity T.c T.E.B.k id
  let Z := Flight.bias T.c T.E.B.k T.E.θ id
  let A := T.c.R*T.c.Q
  let x := β*(F.labelMoment - T.c.labelInput T.E.B.k) - (ω*D+T.c.a^2*Z)
  have he : part A F.labelMoment - center T β ω = β*x/(2*A)/β^2 := by
    unfold center base response x D Z A part
    have := T.c.span
    have := T.c.depth
    field_simp
    ring
  have hp := mul_pos T.c.span T.c.depth
  rw [he,abs_div,abs_div,abs_mul,abs_of_pos hβ,abs_of_pos (by unfold A; positivity : 0 < 2*A),
    abs_of_pos (by positivity : 0 < β^2),← hb.1,← hb.2.1]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity)) (by positivity)

theorem power_error (hβ : 0 < β) (hp : 0 ≤ ρ)
    (ht : ledger F μ r T.E.B.k β ω ρ) (hd : 1-load F.plus ≤ D/β^2)
    (he : |part (T.c.R*T.c.Q) F.labelMoment - center T β ω| ≤ C/β^2) :
    |right μ r - center T β ω| ≤ ρ/β+(D+C)/β^2 ∧
    |left μ r - (1-center T β ω)| ≤ ρ/β+(D+C)/β^2 := by
  let v := part (T.c.R*T.c.Q) F.labelMoment
  obtain ⟨_,_,_,ha,hr,hl,_⟩ := ht
  have hu := mul_le_of_le_one_right (by positivity : 0 ≤ ρ/β) ha
  have hh := add_le_add hu hd
  have hv : |(1-v)-(1-center T β ω)| ≤ C/β^2 := by
    rw [show (1-v)-(1-center T β ω) = -(v-center T β ω) by ring,abs_neg]
    exact he
  rw [add_div D C,←add_assoc]
  exact ⟨(abs_sub_le _ v _).trans (add_le_add (hr.trans hh) he),
    (abs_sub_le _ (1-v) _).trans (add_le_add (hl.trans hh) hv)⟩

theorem power_law : StripPowerTarget := by
  constructor
  · intro T hr β ω hb
    exact ⟨(Rig.driven_flow hr abs_one hb ω).2.2,fun _ hf _ _ _ _ _ h => finite_budget hr hb hf h⟩
  intro B
  obtain ⟨C,hC,hc⟩ := smooth_response.1 B id contDiff_id
  obtain ⟨D,hD,hd⟩ := quadratic_loss B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  obtain ⟨E,hE,he⟩ := dominant_face B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  let M := C/(2*(B.R*B.Q))
  let L := max (D+M) (max (D + driftCost B*E) (layerCost B E))
  have hm : 0 < M := div_pos hC (mul_pos (by norm_num) (mul_pos B.span B.depth))
  have hl : D+M ≤ L := le_max_left _ _
  have hx : D ≤ L := (le_add_of_nonneg_right hm.le).trans hl
  refine ⟨L,hD.trans_le hx,?_⟩
  intro T hr hb
  refine ⟨sensitivity_pos hb,?_⟩
  intro β ω F hβ hw hf ρ μ r hp h
  have hh := zero_lt_one.trans_le hβ
  have hu := Rig.turning hr abs_one hh.le hw hf
  have hv := center_error hb hh (hc _ _ _ _ _ _ hb hu hβ)
  have ht := finite_budget hr hh.le hf h
  have ha := T.c.layer
  obtain ⟨hr',hq,hk,hv',hθ,hp'⟩ := hb
  have hs := (he _ _ _ _ _ _ _ hr' hq hk hv' hθ hp' hu).1
  have hz : β^2*(1-load F.plus) ≤ D := by
    simpa [Flux.leader] using hd _ _ _ _ _ _ _ hr' hq hk hv' hθ hp' hu
  have hj := (le_div_iff₀' (by positivity : 0 < β^2)).mpr hz
  have hk' : (1-load F.plus)/4 ≤ D/β := by
    have hu := hj.trans (div_le_div_of_nonneg_left hD.le hh (by nlinarith only [hβ]))
    linarith only [hu,show 0 ≤ D/β by positivity]
  obtain ⟨ha',hb'⟩ := power_error hh hp ht hj hv
  have hi := div_le_div_of_nonneg_right hl (by positivity : 0 ≤ β^2)
  exact ⟨hj.trans (div_le_div_of_nonneg_right hx (by positivity)),
    ha'.trans (add_le_add le_rfl hi),hb'.trans (add_le_add le_rfl hi),
    thermal_budget ⟨hr',hq,hk,hv',hθ,hp'⟩ hw hh hs hp ht hk'
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))⟩

end Fusion.Geometry.Strip
