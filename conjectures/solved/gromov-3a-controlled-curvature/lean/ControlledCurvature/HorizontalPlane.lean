module

public import ControlledCurvature.ContactMetric

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

def skew (w v : Space) := tau w v - tau v w

lemma eta_lift (x u : Space) : eta x (lift x u) = 0 := by
  simp [eta,lift,tau]

lemma lift_eta (x u : Space) : lift x u + eta x u • axis = u := by
  funext i
  fin_cases i <;> simp [eta,lift,axis,tau]; ring

lemma lift_expansion (x u : Space) :
    lift x u =
      u 0 • lift x (basisVector 0) + u 1 • lift x (basisVector 1) +
      u 2 • lift x (basisVector 2) + u 3 • lift x (basisVector 3) := by
  funext i
  fin_cases i <;> simp [lift,tau,basisVector]; ring

lemma vertical_normal {x : Space} {N : Space →L[ℝ] ℝ}
    (h : ∀ v w : Space, eta x v = 0 → eta x w = 0 → N v = 0 → N w = 0 →
      skew w v ≠ 0 → N (lift x (turn v)) = 0) :
    ∀ u, N (lift x u) = 0 := by
  let a := N (lift x (basisVector 0))
  let b := N (lift x (basisVector 1))
  let c := N (lift x (basisVector 2))
  let d := N (lift x (basisVector 3))
  have he (u) : N (lift x u) = u 0*a + u 1*b + u 2*c + u 3*d := by
    rw [lift_expansion]
    simp only [map_add,map_smul,smul_eq_mul,a,b,c,d]
  let V : Space := ![c+b,d-a,-a-d,-b+c,0]
  let W : Space := ![-d,c,-b,a,0]
  let v := lift x V
  let w := lift x W
  have hv : N v = 0 := by rw [he]; simp [V]; ring
  have hw : N w = 0 := by rw [he]; simp [W]; ring
  have hsk : skew w v = -(a^2+b^2+c^2+d^2) := by
    simp [skew,tau,w,v,W,V,lift]
    ring
  have hturn : N (lift x (turn v)) = -(a^2+b^2+c^2+d^2) := by
    rw [he]
    simp [turn,v,V,lift]
    ring
  have hz : a^2+b^2+c^2+d^2 = 0 := by
    by_contra hn
    have hh := h v w (eta_lift _ _) (eta_lift _ _) hv hw (hsk ▸ neg_ne_zero.mpr hn)
    exact (neg_ne_zero.mpr hn) (hturn.symm.trans hh)
  have ha : a = 0 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hb : b = 0 := by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]
  have hc : c = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]
  have hd : d = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  intro u
  rw [he,ha,hb,hc,hd]
  ring

lemma normal_axis {x : Space} {N : Space →L[ℝ] ℝ} (hn : N ≠ 0)
    (h : ∀ u, N (lift x u) = 0) (v : Space) (hv : N v = 0) : eta x v = 0 := by
  have hne : N axis ≠ 0 := by
    intro hz
    apply hn
    apply ContinuousLinearMap.ext
    intro u
    conv_lhs => rw [← lift_eta x u]
    simp [h,hz]
  have he := congrArg (fun u => N u) (lift_eta x v)
  simp only [map_add,map_smul,smul_eq_mul,h,hv,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right hne

end Obstruction

end Gromov.Controlled
end
