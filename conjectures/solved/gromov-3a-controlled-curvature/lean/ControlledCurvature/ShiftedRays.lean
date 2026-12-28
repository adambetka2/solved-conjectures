module

public import ControlledCurvature.HorizontalRays
public import ControlledCurvature.HorizontalPlane

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Gromov.Curved

def shifted (u v : Space) := v - ((tau u v + tau v u)/2) • axis

lemma endpoint_zero (x : Space) : endpoint x 0 = x := by simp [endpoint,tau]
lemma shifted_zero (v : Space) : shifted 0 v = v := by simp [shifted,tau]

lemma endpoint_continuous : Continuous (fun z : Space × Space => endpoint z.1 z.2) := by
  unfold endpoint tau
  fun_prop

lemma shifted_continuous : Continuous (fun z : Space × Space => shifted z.1 z.2) := by
  unfold shifted tau
  fun_prop

lemma lift_continuous : Continuous (fun z : Space × Space => lift z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lift,tau] <;> fun_prop

lemma affine_deriv (u v : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add u

lemma endpoint_deriv (x u v : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => endpoint x (u + s • v)) (shifted (u+t • v) v) t := by
  have hh := affine_deriv u v t
  have hτ := tau_deriv hh hh
  rw [add_comm (tau v _)] at hτ
  exact (hh.const_add x).sub ((hτ.div_const 2).smul_const axis)

lemma shifted_deriv (u v : Space) :
    HasDerivAt (fun s : ℝ => shifted (u + s • v) v) (-(tau v v • axis)) 0 := by
  have hh := affine_deriv u v 0
  have h₁ := tau_deriv hh (hasDerivAt_const (0:ℝ) v)
  have h₂ := tau_deriv (hasDerivAt_const (0:ℝ) v) hh
  have h := (hasDerivAt_const (0:ℝ) v).sub (((h₁.add h₂).div_const 2).smul_const axis)
  have he : tau v v + tau (u + (0:ℝ) • v) 0 +
      (tau 0 (u + (0:ℝ) • v) + tau v v) = 2*tau v v := by simp [tau]; ring
  simp only [he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),zero_sub] at h
  exact h

lemma eta_shifted (x v w : Space) (s : ℝ) :
    eta (endpoint x (s • w)) (shifted (s • w) v) = eta x v + s * skew w v / 2 := by
  simp [eta,endpoint,shifted,skew,axis,tau]
  ring

lemma shifted_connection (x u v : Space) :
    connection x (shifted u v) =
      eta x (shifted u v) • lift x (turn v) + tau v v • axis := by
  have ht : turn (shifted u v) = turn v := by simp [turn,shifted,axis]
  have hτ : tau (shifted u v) (shifted u v) = tau v v := by simp [tau,shifted,axis]
  rw [connection,ht,hτ]

end Obstruction

end Gromov.Controlled
end
