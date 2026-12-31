module

public import Fusion.Geometry.WindowCharge
public import Fusion.Geometry.WindowCuts

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

theorem capture_window (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hβ : β ∈ Icc (40:ℝ) 50) (hu : |u| ≤ 1) (hv : (field β u).fits k θ v)
    (hf : F.movingSteady k θ v)
    (hfeed : (cuts c).fed c (field β u) k) :
    1-load F.plus ≤ 1/1000000 ∧ F.output (receiver c 1) ≤ Flight.charge c k 1/100000 := by
  obtain ⟨_,hs,hh⟩ := plate_capture c k θ ha _ (field_valid hβ u) v hv _ (cuts_valid c)
    hfeed (cuts_ready ha hr hβ hu) F hf
  have ht := (window_time ha hr hβ hu hv hf).1
  have he := cuts_side ha hr hu β (F := F) (by linarith only [ht,sq_nonneg c.R])
  have hj : F.leader (field β u).e = load F.plus := by simp [Flux.leader,field]
  rw [hj] at hh
  refine ⟨by linarith only [hh,he,cuts_back c],(receiver_output F 1).2.trans ?_⟩
  have hw : crossLoss F 1 ≤ 1/2000000 := hs.trans he
  rw [Cell.diameterSq,hr.1]
  linarith only [(charge_range hr).1,mul_le_mul_of_nonneg_left hw (sq_nonneg c.R),sq_nonneg c.R]

theorem signal_window (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hβ : β ∈ Icc (40:ℝ) 50) (hu : |u| ≤ 1) (hv : (field β u).fits k θ v)
    (hf : F.movingSteady k θ v)
    (hfeed : (cuts c).fed c (field β u) k) :
    |β*(F.labelMoment-c.labelInput k)-u*Flight.charge c k 1| ≤
      Flight.charge c k 1*(|u|/8+1/50) := by
  have hh := (((direct_response c k θ ha).2 _ (field_valid hβ u)).2 v hv).2 F hf
  obtain ⟨ho,_,_,hg,_,_,_,hs,_⟩ := hh
  have hp := (capture_window ha hr hβ hu hv hf hfeed).2
  obtain ⟨_,ht,hd⟩ := window_time ha hr hβ hu hv hf
  have hn : 0 ≤ F.weighted := integral_nonneg fun _ => by positivity
  have hβ' : 0 ≤ β := by linarith only [hβ.1]
  have h₁ : β*(1/64*occupation F k θ+4*(k^2*c.a^2)*F.weighted) ≤
      β*(1/64+4/1000000)*F.weighted := by
    rw [mul_assoc β _ F.weighted]
    refine mul_le_mul_of_nonneg_left ?_ hβ'
    linarith only [hg,mul_le_mul_of_nonneg_right (Cell.reversal_alpha ha hr) hn]
  have h₂ : 0 ≤ Flight.charge c k 1 := by linarith only [(charge_range hr).1,sq_nonneg c.R]
  change |β*(F.labelMoment-c.labelInput k)-1*u*Flight.charge c k 1| ≤
    |u| *(F.output (receiver c 1)+1*occupation F k θ+(field β u).cost c k θ*F.weighted)+
    β*(1/64*occupation F k θ+4*(k^2*c.a^2)*F.weighted) at hs
  rw [one_mul] at hs
  have ho' : 0 ≤ F.output (receiver c 1) := ho
  exact hs.trans (by linarith only [hp,h₁,h₂,hd,mul_le_mul_of_nonneg_left ht (abs_nonneg u),
    mul_le_of_le_one_left ho' hu])

end Fusion.Geometry.Deployment
