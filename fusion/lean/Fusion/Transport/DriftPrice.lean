module

public import Fusion.Transport.Variation
public import Fusion.Transport.TiltGate
public import Fusion.Geometry.FlightRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Filter Topology

variable {S : Cell} {u : Test} {v w : Flow S} {k θ m : ℝ} {ψ : Rect S → ℝ}

theorem price_split (k θ : ℝ) (v w : Flow S) (hu : ContDiff ℝ 2 u) (z : Rect S) (α : ℝ) :
    let p := (v z).1-(w z).1-α*z.1.val
    let q := (v z).2-(w z).2+α*z.2.val
    moving k θ v u z = moving k θ w u z + α*deriv (orbit z.1 z.2 u) 0 +
      ((p-q)/2)*deriv (diagonal z.1 z.2 (-1) u) 0 +
      ((p+q)/2)*deriv (diagonal z.1 z.2 1 u) 0 := by
  intro p q
  have hd := hu.differentiable (by decide)
  have he : v z = w z + α • (z.1.val,-z.2.val) +
      ((p-q)/2) • ((1:ℝ),(-1:ℝ)) + ((p+q)/2) • ((1:ℝ),(1:ℝ)) := by
    ext <;> simp only [p,q,Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_eq_mul] <;> ring
  rw [moving,moving,Drive.drift_operator _ hd,Drive.drift_operator _ hd,he,
    map_add,map_add,map_add,map_smul,map_smul,map_smul,Flight.orbit_slope hu,
    Drive.turn hd,Drive.turn hd]
  simp only [smul_eq_mul,add_assoc]

theorem directional_price {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    x*y-d*y^2 ≤ x^2/(4*d) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (x-2*d*y)]

theorem rate_price (ha : admissible S k θ) (hp : priced k θ v w ψ)
    (hu : ContDiff ℝ 2 u) (z : Rect S) (hn : moving k θ w u z ≤ 0) {b : ℝ} (hb : 0 ≤ b) :
    b*moving k θ v u z - b^2*dissipation k θ u z ≤ ψ z := by
  obtain ⟨α,hα⟩ := hp z
  let h := heightSq k z.1 z.2
  let r := strength k θ z.1 z.2
  let p := (v z).1-(w z).1-α*z.1.val
  let q := (v z).2-(w z).2+α*z.2.val
  let j := deriv (orbit z.1 z.2 u) 0
  let l := deriv (diagonal z.1 z.2 (-1) u) 0
  let t := deriv (diagonal z.1 z.2 1 u) 0
  have hh : 0 < h := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4)
    (height_range ha.1.le ha.2.1 (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  have hr : 0 < r := one_div_pos.mpr (metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).2.1
  have hl := S.layer
  have hv := directional_price (mul_pos hh hr) α (b*j)
  rw [← mul_assoc (4:ℝ) h r] at hv
  have h₁ := directional_price (show 0 < 2*S.a^2 by positivity) (p-q) (b*l/2)
  have h₂ := directional_price (show 0 < 2*S.a^2*h by positivity) (p+q) (b*t/2)
  rw [show 4*(2*S.a^2) = 8*S.a^2 by ring] at h₁
  rw [show 4*(2*S.a^2*h) = 8*S.a^2*h by ring] at h₂
  apply le_trans _ hα
  rw [price_split k θ v w hu z α]
  change b*(moving k θ w u z+α*j+(p-q)/2*l+(p+q)/2*t)-
    b^2*(h*r*j^2+S.a^2*(l^2+h*t^2)/2) ≤
    α^2/(4*h*r)+(p-q)^2/(8*S.a^2)+(p+q)^2/(8*S.a^2*h)
  linarith only [hv,h₁,h₂,mul_nonpos_of_nonneg_of_nonpos hb hn]

def safeLog (m x : ℝ) : ℝ := log (level m x)

theorem safeLog_smooth (hm : 0 < m) : ContDiff ℝ 2 (safeLog m) :=
  (level_smooth m).log (fun x => (level_pos hm x).ne')

theorem safeLog_rate (ha : admissible S k θ) (hp : priced k θ v w ψ)
    (hu : ContDiff ℝ 2 u) (z : Rect S) (hn : moving k θ w u z ≤ 0)
    (hm : 0 < m) (hl : m < u (point z)) :
    moving k θ v (fun p => safeLog m (u p)) z ≤ ψ z := by
  have he : safeLog m =ᶠ[𝓝 (u (point z))] log := by
    filter_upwards [lt_mem_nhds hl] with x hx
    rw [safeLog,level_eq hm (le_of_lt hx)]
  rw [moving_profile k θ v hu (safeLog_smooth hm),he.deriv_eq,he.deriv.deriv_eq,
    deriv_log,funext deriv_log,deriv_inv']
  simp only [← inv_pow,neg_mul,← sub_eq_add_neg]
  exact rate_price ha hp hu z hn (inv_nonneg.mpr (hm.trans hl).le)

end Island

end Fusion.Transport
