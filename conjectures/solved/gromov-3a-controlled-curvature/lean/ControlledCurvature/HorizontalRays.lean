module

public import ControlledCurvature.RadialGeodesics

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Gromov.Curved

def endpoint (x v : Space) := x + v - (tau v v / 2) • axis

lemma tau_deriv {x v : ℝ → Space} {u w : Space} {t : ℝ}
    (hx : HasDerivAt x u t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => tau (x s) (v s)) (tau u (v t) + tau (x t) w) t := by
  have hd := ((apply_component hx 2).mul (apply_component hv 0)).add
    ((apply_component hx 3).mul (apply_component hv 1))
  convert hd using 1
  · rfl
  unfold tau
  ring

private lemma flat_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f 0 t) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = f 0 :=
  constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    fun t ht => (h t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt

theorem horizontal_ray {P v : ℝ → Space} (h0 : eta (P 0) (v 0) = 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt P (v t) t ∧
      HasDerivAt v (-connection (P t) (v t)) t) :
    P 1 = endpoint (P 0) (v 0) := by
  have hη : ∀ t ∈ Icc (0:ℝ) 1, eta (P t) (v t) = 0 := by
    intro r hr
    refine (flat_derivative (f := fun t => eta (P t) (v t)) ?_ r hr).trans h0
    intro t ht
    have hh := eta_deriv (h _ ht).1 (h _ ht).2
    rw [show eta (P t) (-connection (P t) (v t)) = -tau (v t) (v t) from
      (show eta (P t) (-connection (P t) (v t)) = -eta (P t) (connection (P t) (v t))
        by simp [eta,tau]; ring).trans (congrArg Neg.neg (eta_connection _ _)),add_neg_cancel] at hh
    exact hh
  have hv (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt v (-(tau (v t) (v t) • axis)) t := by
    simpa only [connection,hη _ ht,zero_smul,zero_add] using (h _ ht).2
  have hτ : ∀ t ∈ Icc (0:ℝ) 1, tau (v t) (v t) = tau (v 0) (v 0) := by
    apply flat_derivative (f := fun t => tau (v t) (v t))
    intro t ht
    simpa [tau,axis] using tau_deriv (hv _ ht) (hv _ ht)
  let a := tau (v 0) (v 0) • axis
  have hv' (t) (ht : t ∈ Icc (0:ℝ) 1) : v t + t • a = v 0 := by
    have he : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => v s + s • a) 0 s := by
      intro s hs
      have hd := (hasDerivAt_id' s).smul_const a
      rw [one_smul] at hd
      have H := (hv _ hs).add hd
      rw [hτ s hs,show tau (v 0) (v 0) • axis = a from rfl,neg_add_cancel] at H
      exact H
    simpa using flat_derivative he t ht
  have he : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => P s - s • v 0 + (s^2/2) • a) 0 t := by
    intro t ht
    have hd := (hasDerivAt_id' t).smul_const (v 0)
    have hq : HasDerivAt (fun s : ℝ => s^2/2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      norm_num
    have H := ((h t ht).1.sub hd).add (hq.smul_const a)
    rw [one_smul,show v t - v 0 + t • a = 0 by rw [sub_add_eq_add_sub,hv' t ht,sub_self]] at H
    exact H
  have hk := flat_derivative he 1 (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_smul,
    sub_zero,zero_mul,add_zero,a,smul_smul,one_div,inv_mul_eq_div] at hk
  unfold endpoint
  rw [← hk]
  abel

theorem horizontal_endpoint {x : Space} {p : Plane → Space} {V : Set Plane}
    (h : ExponentialSlice contactMetric x p V)
    {u : Plane} (hu : u ∈ V) (he : eta x (fderiv ℝ p 0 u) = 0) :
    p u = endpoint x (fderiv ℝ p 0 u) := by
  have hz : eta (p ((0:ℝ) • u)) (fderiv ℝ p ((0:ℝ) • u) u) = 0 := by
    simpa only [zero_smul,h.2.2.2.1] using he
  simpa only [one_smul,zero_smul,h.2.2.2.1] using horizontal_ray hz (slice_radial h hu)

end Obstruction

end Gromov.Controlled
end
