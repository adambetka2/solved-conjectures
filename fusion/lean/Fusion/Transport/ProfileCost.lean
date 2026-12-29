module

public import Fusion.Transport.ScaledMark

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Filter Topology

def profileCost (R Q ρ : ℝ) : ℝ := max (broadCost R Q ρ) (4*shutterCost Q ρ*windowCost R)

structure MarkedProfile (R Q ρ t H : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  scaled : ∀ x, |x| ≤ R*Q → Scaled f x H (profileCost R Q ρ * broad ρ t (R*H) x)
  flat : ∀ x, x < ρ → deriv f x = 0 ∧ deriv (deriv f) x = 0

variable {R Q ρ t x d H U V : ℝ} {f : ℝ → ℝ}

theorem profile_cost_pos (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) :
    0 < profileCost R Q ρ := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  unfold shutterCost windowCost
  positivity

theorem scaled_broad (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ)
    (ht : |t| ≤ R*Q) (hp : 0 < H) (hH : H ≤ 2*Q) (hx : |x| ≤ R*Q) :
    Scaled (broad ρ t (R*H)) x H (broadCost R Q ρ * broad ρ t (R*H) x) := by
  let B := flattenedCost (R*Q) ρ
  let g := flattened ρ t
  let v := kernel 0 (R*H) (g x)
  have hv : 0 < v := kernel_pos _ _ _
  have hb : 0 ≤ B := by unfold B flattenedCost; positivity
  have hg : ContDiff ℝ 2 g := flattened_smooth _ _
  have h₁ (z : ℝ) := (hg.differentiable (by decide) z).hasDerivAt
  have h₂ := ((deriv_smooth hg).differentiable one_ne_zero x).hasDerivAt
  have he := composition_rates (kernel_smooth 0 (R*H)) h₁ h₂
  change deriv (broad ρ t (R*H)) x = _ ∧ deriv (deriv (broad ρ t (R*H))) x = _ at he
  obtain ⟨hl,hu⟩ := kernel_rates (mul_pos hr hp) 0 (g x)
  obtain ⟨hi,hj⟩ := flattened_rates hρ hx ht
  have ha : 0 ≤ B/R := by positivity
  have hc : 0 ≤ 6*B^2/R^2 := by positivity
  have hd : 0 ≤ B*(2*Q)/R := by positivity
  have hz : 1 ≤ broadCost R Q ρ := by
    change 1 ≤ 1+B/R+6*B^2/R^2+B*(2*Q)/R
    linarith only [ha,hc,hd]
  refine ⟨hv.le,le_mul_of_one_le_left hv.le hz,?_,?_⟩
  · rw [he.1,abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hl hi (abs_nonneg _) (by
      change 0 ≤ v/(R*H)
      positivity)) hp.le).trans ?_
    change v/(R*H)*B*H ≤ broadCost R Q ρ*v
    rw [show v/(R*H)*B*H = B/R*v by field_simp]
    exact mul_le_mul_of_nonneg_right (by
      change B/R ≤ 1+B/R+6*B^2/R^2+B*(2*Q)/R
      linarith only [hc,hd]) hv.le
  rw [he.2]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_pow]
  have hy := mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) hi 2) (sq_nonneg _) (by
    change 0 ≤ 6*v/(R*H)^2
    positivity)
  have hz' := mul_le_mul hl hj (abs_nonneg _) (by
    change 0 ≤ v/(R*H)
    positivity)
  refine (mul_le_mul_of_nonneg_right (add_le_add hy hz') (sq_nonneg _)).trans ?_
  change (6*v/(R*H)^2*B^2+v/(R*H)*B)*H^2 ≤ broadCost R Q ρ*v
  rw [show (6*v/(R*H)^2*B^2+v/(R*H)*B)*H^2 = (6*B^2/R^2+B*H/R)*v by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ hv.le
  change 6*B^2/R^2+B*H/R ≤ 1+B/R+6*B^2/R^2+B*(2*Q)/R
  linarith only [ha,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH hb) hr.le]

theorem broad_profile (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (ht : |t| ≤ R*Q)
    (hp : 0 < H) (hH : H ≤ 2*Q) : MarkedProfile R Q ρ t H (broad ρ t (R*H)) := by
  refine ⟨broad_smooth _ _ _,fun x hx =>
    (scaled_broad hr hq hρ ht hp hH hx).weaken (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (kernel_pos _ _ _).le),fun x hx => ?_⟩
  have he := broad_off hρ hx t (R*H)
  simp [he.deriv_eq,he.deriv.deriv_eq]

theorem trim_profile (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (hp : 0 < H)
    (hH : H ≤ 2*Q) (hf : ContDiff ℝ 2 f)
    (hc : ∀ x, Scaled f x H (windowCost R*kernel t (R*H) x)) :
    MarkedProfile R Q ρ t H (trim ρ f) := by
  refine ⟨trim_smooth _ hf,fun x _ => ?_,fun x hx => ?_⟩
  · have he := Scaled.product hp (shutter_smooth ρ) hf (scaled_shutter hq hρ hp hH x) (hc x)
    refine he.weaken ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _) (broad_le _ _ _ _) (kernel_pos _ _ _).le
      (profile_cost_pos hr hq hρ).le
  have he := trim_off hρ hx f
  simp [he.deriv_eq,he.deriv.deriv_eq]

end Island

end Fusion.Transport
