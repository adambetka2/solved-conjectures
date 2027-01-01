module

public import Fusion.Geometry.FieldTolerance
public import Fusion.Geometry.FlightError

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem reach_pos (c : Cell) (e : ℝ) : 0 < reach c e := by
  unfold reach
  split
  · exact c.span
  exact c.depth

theorem receiver_input (c : Cell) (k : ℝ) : charge c k 1 = sensitivity c k id := by
  simp [charge,receiver,axes,reach,potential,sensitivity]

theorem potential_zero (q : ℝ) (y : ℝ) :
    potential q (q,y) = 0 ∧ potential q (-q,y) = 0 := by
  simp [potential]

theorem face_potential {R : ℝ} (hr : 0 < R) (y : ℝ) (μ : FiniteMeasure (Segment R)) :
    let a := Transport.trace μ (fun x => potential R (x,y))
    0 ≤ a ∧ a ≤ (R^2+y^2)/2*load μ := by
  have h (x : ℝ) (hx : |x| ≤ R) :
      0 ≤ potential R (x,y) ∧ potential R (x,y) ≤ (R^2+y^2)/2 := by
    have hh := sub_nonneg.mpr (sq_le_sq.mpr (hx.trans (le_abs_self _)))
    rw [potential]
    refine ⟨by positivity,?_⟩
    simp only
    field_simp
    exact sub_le_self _ (sq_nonneg x)
  have hn : 0 ≤ Transport.trace μ (fun x => potential R (x,y)) :=
    integral_nonneg fun x => (h _ (abs_le.mpr x.property)).1
  refine ⟨hn,(le_abs_self _).trans (trace_bound μ ?_)⟩
  intro x hx
  exact (abs_of_nonneg (h x hx).1).le.trans (h x hx).2

theorem receiver_output (F : Flux c) (e : ℝ) :
    0 ≤ F.output (receiver c e) ∧ F.output (receiver c e) ≤ c.diameterSq * crossLoss F e / 2 := by
  by_cases he : e = 1
  · have hh := face_potential c.span c.Q F.high
    have hl := face_potential c.span (-c.Q) F.low
    simp only [neg_sq] at hl
    simp only [Flux.output,receiver,Function.comp_apply,reach,axes,crossLoss,he,ite_true,
      (potential_zero _ _).1,(potential_zero _ _).2,trace_const,mul_zero,zero_add]
    refine ⟨add_nonneg hh.1 hl.1,(add_le_add hh.2 hl.2).trans_eq ?_⟩
    unfold Cell.diameterSq Flux.escape
    ring
  have hp := face_potential c.depth c.R F.plus
  have hm := face_potential c.depth (-c.R) F.minus
  simp only [neg_sq] at hm
  simp only [Flux.output,receiver,Function.comp_apply,reach,axes,crossLoss,ite_eq_right he,Prod.swap_prod_mk,
    (potential_zero _ _).1,(potential_zero _ _).2,trace_const,mul_zero,add_zero]
  refine ⟨add_nonneg hp.1 hm.1,(add_le_add hp.2 hm.2).trans_eq ?_⟩
  unfold Cell.diameterSq
  ring

def gainMass (k θ : ℝ) (z : Rect c) : ℝ := Island.gain k θ z.1 z.2*(z.1.val^2+z.2.val^2)

theorem gain_int (ha : admissible c k θ) (F : Flux c) :
    Integrable (gainMass k θ) (F.heat : Measure (Rect c)) :=
  density_int ha ((continuous_fst.pow 2).add (continuous_snd.pow 2)) F

theorem gain_bounds (ha : admissible c k θ) (F : Flux c) :
    c.minimumGain k θ*F.weighted ≤ occupation F k θ ∧ occupation F k θ ≤ F.weighted := by
  have hh := gain_int ha F
  have hl := integral_mono (F.weighted_integrable.const_mul (c.minimumGain k θ)) hh
    (fun z => mul_le_mul_of_nonneg_right (gain_range ha z).1 (by positivity))
  rw [integral_const_mul] at hl
  exact ⟨hl,integral_mono hh F.weighted_integrable
    fun z => mul_le_of_le_one_left (by positivity) (gain_range ha z).2⟩

end Fusion.Geometry.Flight
