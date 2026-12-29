module

public import Fusion.Geometry.WindowForce

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

theorem source_charge {R x z : ℝ} (hr : 0 < R) (hx : |x| ≤ 9*R/16) (hz : |z| ≤ 9*R/16) :
    R^2/3 ≤ Flight.potential R (x,z) ∧ Flight.potential R (x,z) ≤ 2*R^2/3 := by
  have hh : x^2 ≤ (9*R/16)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hg : z^2 ≤ (9*R/16)^2 := sq_le_sq.mpr (hz.trans (le_abs_self _))
  have hn : 0 ≤ R^2-x^2 := by linarith only [hh,sq_nonneg R]
  have hp := le_mul_of_one_le_right hn
    (le_add_of_nonneg_right (by positivity : 0 ≤ z^2/R^2) : 1 ≤ 1+z^2/R^2)
  have he := mul_le_mul_of_nonneg_right (sub_le_self (R^2) (sq_nonneg x))
    (by positivity : 0 ≤ 1+z^2/R^2)
  rw [show R^2*(1+z^2/R^2)=R^2+z^2 by field_simp] at he
  rw [Flight.potential]
  constructor <;> linarith only [hh,hg,hp,he,sq_nonneg R]

theorem charge_range (hr : c.reversalRange k θ) :
    c.R^2/3 ≤ Flight.charge c k 1 ∧ Flight.charge c k 1 ≤ 2*c.R^2/3 := by
  let f (x : ℝ) := receiver c 1 (bentX k x (c.sourceY x),bentY k x (c.sourceY x))
  have hh : Continuous f := (receiver_regular c 1).continuous.comp (c.bent_continuous k)
  have hx (x : ℝ) (hp : |x-c.d| ≤ c.w+c.b) : c.R^2/3 ≤ f x ∧ f x ≤ 2*c.R^2/3 := by
    obtain ⟨hl,hu⟩ := hr.2.2.2.2 x hp
    simpa [f,receiver,reach,axes] using source_charge c.span hl hu
  exact ⟨c.incident_floor hh fun x hp => (hx x hp).1,
    (c.incident_compare hh continuous_const fun x hp => (hx x hp).2).trans_eq (c.incident_const _)⟩

theorem signal_range (ht : eligible T) :
    response T ∈ Icc (1/6:ℝ) (1/3) := by
  have hp := T.c.span
  have hg := charge_range ht.2.1
  rw [response,ht.2.1.1,← receiver_input]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [hg.1]),
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hg.2])⟩

theorem window_time (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hβ : β ∈ Icc (40:ℝ) 50) (hu : |u| ≤ 1) (hv : (field β u).fits k θ v)
    (hf : F.movingSteady k θ v) :
    F.weighted ≤ c.R^2/48 ∧
    occupation F k θ+(field β u).cost c k θ*F.weighted ≤ Flight.charge c k 1/8 ∧
    β*F.weighted ≤ 5*Flight.charge c k 1/4 := by
  let d := field β u
  have hh : d.response F k θ := (((direct_response c k θ ha).2 d (field_valid hβ u)).2 v hv).2 F hf
  obtain ⟨_,_,_,hg,_,_,_,_,h⟩ := hh
  have hs : d.cost c k θ ≤ 151/50 := cost_small ha hr hu β
  have hb : (β-1)*(23/25) ≤ d.floorRate c k θ := floor_large ha hr hβ u
  have hl : 32 ≤ d.floorRate c k θ-d.cost c k θ := by linarith only [hs,hb,hβ.1]
  have hl' : 8*(1+d.cost c k θ) ≤ d.floorRate c k θ-d.cost c k θ := by
    linarith only [hs,hb,hβ.1]
  have hl'' : 4*β ≤ 5*(d.floorRate c k θ-d.cost c k θ) := by
    linarith only [hs,hb,hβ.1]
  have he : 0 < d.floorRate c k θ-d.cost c k θ := by linarith only [hl]
  have ht := (le_div_iff₀ he).mp (h (sub_pos.mp he)).2
  change F.weighted*(d.floorRate c k θ-d.cost c k θ) ≤ Flight.charge c k 1 at ht
  have hn : 0 ≤ F.weighted := integral_nonneg fun _ => by positivity
  exact ⟨by linarith only [ht,(charge_range hr).2,mul_le_mul_of_nonneg_left hl hn],
    by linarith only [ht,hg,mul_le_mul_of_nonneg_left hl' hn],
    by linarith only [ht,mul_le_mul_of_nonneg_left hl'' hn]⟩

end Fusion.Geometry.Deployment
