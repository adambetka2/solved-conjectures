module

public import ControlledCurvature.SignBoundary
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Gromov.Curved

def tau (x v : Space) : ℝ := x 2*v 0 + x 3*v 1
def eta (x v : Space) : ℝ := v 4 + tau x v

def lateral (u v : Space) : ℝ :=
  u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3

def contactMetric (x : Space) (i j : Fin 5) : ℝ :=
  lateral (basisVector i) (basisVector j) + eta x (basisVector i) * eta x (basisVector j)

def axis : Space := ![0,0,0,0,1]

def lift (x u : Space) : Space := ![u 0,u 1,u 2,u 3,-tau x u]

def turn (u : Space) : Space := ![u 2,u 3,-u 0,-u 1,0]

def connection (x u : Space) : Space :=
  eta x u • lift x (turn u) + tau u u • axis

lemma metric_pair (x u v : Space) :
    contract (contactMetric x) u v = lateral u v + eta x u * eta x v := by
  simp [contract,contactMetric,lateral,eta,tau,basisVector,Fin.sum_univ_succ,Pi.single_apply]
  ring

lemma metric_positive (x u : Space) (hu : u ≠ 0) : 0 < contract (contactMetric x) u u := by
  rw [metric_pair]
  unfold lateral
  have hge (a : ℝ) : 0 ≤ a*a := mul_self_nonneg a
  by_contra! h
  have he (i : Fin 5) (hi : i ≠ 4) : u i = 0 := by
    fin_cases i <;> norm_num at *
    all_goals nlinarith only [h,hge (u 0),hge (u 1),hge (u 2),hge (u 3),hge (eta x u)]
  have he' : eta x u = 0 := by
    nlinarith only [h,hge (u 0),hge (u 1),hge (u 2),hge (u 3)]
  have h4 : u 4 = 0 := by simpa [eta,tau,he 0 (by decide),he 1 (by decide)] using he'
  exact hu (funext fun i => by by_cases hi : i = 4; exact hi.symm ▸ h4; exact he i hi)

theorem contact_regular : Gromov.Curved.Metric contactMetric := by
  constructor
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    unfold contactMetric eta tau
    fun_prop
  · intro x i j
    unfold contactMetric lateral
    ring
  exact fun x u h => by_contra fun hu => (metric_positive x u hu).ne (h u).symm

lemma eta_deriv {x v : ℝ → Space} {u w : Space} {t : ℝ}
    (hx : HasDerivAt x u t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => eta (x s) (v s)) (tau u (v t) + eta (x t) w) t := by
  have hd := (apply_component hv 4).add (((apply_component hx 2).mul (apply_component hv 0)).add
    ((apply_component hx 3).mul (apply_component hv 1)))
  convert hd using 1
  · rfl
  unfold eta tau
  ring

lemma metric_deriv (x u v w : Space) :
    contract (fderiv ℝ contactMetric x u) v w = tau u v * eta x w + eta x v * tau u w := by
  have hm := (contact_regular.smooth.differentiable (by simp) x).hasFDerivAt
  have hd := hm.comp_hasDerivAt_of_eq 0 (line x u) (by simp)
  have he := contract_deriv hd (hasDerivAt_const (0:ℝ) v) (hasDerivAt_const (0:ℝ) w)
  have hf := ((eta_deriv (line x u) (hasDerivAt_const (0:ℝ) v)).mul
    (eta_deriv (line x u) (hasDerivAt_const (0:ℝ) w))).const_add (lateral v w)
  simp only [Function.comp_apply,metric_pair,zero_smul,add_zero] at he hf
  have h := he.unique hf
  simpa [lateral,tau,eta] using h

lemma contact_koszul (x u w : Space) :
    koszul contactMetric x u u w = 2 * contract (contactMetric x) (connection x u) w := by
  rw [koszul,metric_deriv,metric_deriv,metric_pair]
  simp [connection,lateral,eta,tau,lift,turn,axis]
  ring

theorem contact_gamma (x u : Space) : gamma contactMetric (x,u) = connection x u := by
  funext i
  have he := contact_regular.dual x (basisVector i)
  have hh := contraction (contactMetric x) (connection x u) (sharp contactMetric x (basisVector i))
  rw [he] at hh
  change koszul contactMetric x u u (sharp contactMetric x (basisVector i)) / 2 = _
  rw [contact_koszul,← hh]
  simp [basisVector,Pi.single_apply]

lemma eta_connection (x u : Space) : eta x (connection x u) = tau u u := by
  simp [connection,lift,axis,eta,tau]
  ring

lemma connection_scale (x u : Space) (a : ℝ) :
    connection x (a • u) = (a^2) • connection x u := by
  funext i
  fin_cases i <;> simp [connection,lift,axis,eta,tau,turn] <;> ring

end Obstruction

end Gromov.Controlled
end
