module

public import Fusion.Geometry.PeakConcentration
public import Fusion.Geometry.ThermalPeak
public import Fusion.Transport.HingeBounds
public import Fusion.Transport.Reversal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {F : Flux c} {v : Flow c}
    {m₀ k θ β ω t t₀ r u x z s h d C L U ε : ℝ}

theorem green_label (c : Cell) (t x : ℝ) :
    2*(c.R*c.Q)*green t (part (c.R*c.Q) x)+max (x-cut c t) 0 =
      (1-t)*(c.R*c.Q)+(1-t)*x := by
  have hp := area_pos c
  have hx : 2*(c.R*c.Q)*part (c.R*c.Q) x = c.R*c.Q+x := by
    unfold part
    have := c.span
    have := c.depth
    field_simp
  have ht := congrArg (t * ·) hx
  unfold green cut
  rcases le_total (part (c.R*c.Q) x) t with h|h
  · have he := mul_le_mul_of_nonneg_left h hp.le
    rw [min_eq_right h,max_eq_right (by linarith only [he,hx])]
    linarith only [hx,ht]
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [min_eq_left h,max_eq_left (by linarith only [he,hx])]
  linarith only [ht]

theorem green_incident (c : Cell) (k t : ℝ) :
    2*(c.R*c.Q)*ambient c k t + bentInput c k (fun x y => max (x*y-cut c t) 0) =
      (1-t)*(c.R*c.Q)+(1-t)*c.labelInput k := by
  let f x := 2*(c.R*c.Q)*green t (address c k x)
  let g x := max (sampleLabel c k x-cut c t) 0
  have hf : Continuous f := continuous_const.mul (inlet_cont _ _ _)
  have hg : Continuous g := ((label_continuous _ _).sub continuous_const).max continuous_const
  have hs : Continuous (fun x => (1-t)*sampleLabel c k x) :=
    continuous_const.mul (label_continuous _ _)
  have he : (fun x => f x+g x) = fun x => (1-t)*(c.R*c.Q)+(1-t)*sampleLabel c k x :=
    funext fun _ => green_label _ _ _
  have hi := congrArg c.incident he
  rw [c.incident_add hf hg,c.incident_add continuous_const hs,Cell.incident_const,
    Cell.incident_scale] at hi
  rw [Cell.incident_scale] at hi
  exact hi

theorem green_export (hf : F.movingSteady k θ v) (t : ℝ) :
    2*(c.R*c.Q)*observed F (green t)+
      F.output (carried (fun x => max (x-cut c t) 0)) =
      (1-t)*(c.R*c.Q)+(1-t)*F.labelMoment := by
  let f := carried (fun x => green t (part (c.R*c.Q) x))
  let g := carried (fun x => max (x-cut c t) 0)
  let j : Test := fun x => x.1*x.2
  have hf' : Continuous ((2*(c.R*c.Q)) • f) := by
    have hc : Continuous f := by unfold f carried part green; fun_prop
    exact continuous_const.mul hc
  have hg : Continuous g := by unfold g carried; fun_prop
  have hj : Continuous ((1-t) • j) := continuous_const.mul (continuous_fst.mul continuous_snd)
  have he : (2*(c.R*c.Q)) • f+g = (fun _ => (1-t)*(c.R*c.Q)) + (1-t) • j :=
    funext fun _ => green_label _ _ _
  have hi := congrArg F.output he
  rw [F.output_add hf' hg,F.output_add continuous_const hj,F.moving_const hf,
    F.output_scale,F.output_scale] at hi
  exact hi

theorem hinge_identity (hf : F.movingSteady k θ v) (t : ℝ) :
    2*(c.R*c.Q)*(ambient c k t-observed F (green t)) =
      F.hingeShift k (cut c t)-(1-t)*(F.labelMoment-c.labelInput k) := by
  unfold Flux.hingeShift
  linarith only [green_incident c k t,green_export hf t]

theorem hinge_drift (hf : F.movingSteady k θ v) (hv : Island.transverse v |ω|)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |2*(c.R*c.Q)*(ambient c k t-observed F (green t))-F.hingeShift k (cut c t)| ≤
      F.hingeCost k |ω| := by
  rw [hinge_identity hf,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have he := F.moment_bracket (A := -(|ω|+4*(k^2*c.a^2))) (B := |ω|+4*(k^2*c.a^2)) hf
    (fun z => by rw [neg_mul]; exact abs_le.mp (current_abs k hv z))
  rw [neg_mul] at he
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1] : 1-t ≤ 1)).trans
    ((abs_le.mpr he).trans_eq (by unfold Flux.hingeCost; ring))

end Fusion.Geometry.Strip
