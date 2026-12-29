module

public import Fusion.Transport.ShearCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry

variable {S : Cell} {u : Test} {v : Flow S} {k θ x y ζ B U H : ℝ} {f : ℝ → ℝ}

theorem moving_mark (k θ : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u)
    (hf : ContDiff ℝ 2 f) (z : Rect S) :
    moving k θ v (marked u f) z =
      moving k θ v u z*f (z.1.val*z.2.val)+
        S.a^2*(slopeCost k u z.1 z.2*deriv f (z.1.val*z.2.val)+
          Geometry.normSq k z.1 z.2*u (z.1,z.2)*deriv (deriv f) (z.1.val*z.2.val))+
        u (z.1,z.2)*across v z*deriv f (z.1.val*z.2.val) := by
  rw [moving,moving,generator,generator,parallel_mark hu,perpendicular_mark hu hf,advection,advection,
    (marked_rates hu hf _ _ _).1,(marked_rates hu hf _ _ _).1,across]
  ring

theorem slip_mark (k θ : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u)
    (hf : ContDiff ℝ 2 f) (z : Rect S) :
    moving k θ v (marked u f) z =
      slip k θ v u z*f (z.1.val*z.2.val)+
        S.a^2*(perpendicular k u z.1 z.2*f (z.1.val*z.2.val)+
          slopeCost k u z.1 z.2*deriv f (z.1.val*z.2.val)+
          Geometry.normSq k z.1 z.2*u (z.1,z.2)*deriv (deriv f) (z.1.val*z.2.val))+
        u (z.1,z.2)*across v z*deriv f (z.1.val*z.2.val) := by
  rw [moving_mark k θ v hu hf,moving,generator,slip]
  ring

theorem shear_mark_estimate {e p q r c : ℝ}
    (hp : 0 < H) (hH : H ≤ 2*S.Q) (hz : 0 ≤ ζ) (hb : 0 ≤ B)
    (he : |e| ≤ B) (h₁ : |p| ≤ B) (h₂ : |q| ≤ B) (hr : |r| ≤ B)
    (hc : |c| ≤ ζ*(S.R^2+S.Q^2)) (hf : Scaled f x H U) :
    |S.a^2*(e*f x+p*deriv f x+q*deriv (deriv f) x)+r*c*deriv f x| ≤
      B*U*markFactor S.R S.Q*shearScale S ζ H := by
  have hu := hf.nonneg.trans hf.value
  have hq := S.depth
  have hR := S.span
  have hl : |e*f x+p*deriv f x+q*deriv (deriv f) x| * H^2 ≤
      B*U*((2*S.Q)^2+2*S.Q+1) := by
    refine (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (sq_nonneg _)).trans ?_
    have h₀ := mul_le_mul (mul_le_mul he hf.value hf.nonneg hb)
      (pow_le_pow_left₀ hp.le hH 2) (sq_nonneg _) (mul_nonneg hb hu)
    have h₃ := mul_le_mul (mul_le_mul h₁ hf.first (by positivity) hb)
      hH hp.le (mul_nonneg hb hu)
    have h₄ := mul_le_mul h₂ hf.second (by positivity) hb
    simp only [abs_mul,abs_of_nonneg hf.nonneg]
    linarith only [h₀,h₃,h₄]
  have hm : |r*c*deriv f x| * H ≤ B*U*(ζ*(S.R^2+S.Q^2)) := by
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul (mul_le_mul hr hc (abs_nonneg _) hb) hf.first
      (by positivity) (by positivity)]
  have h₅ : |S.a^2*(e*f x+p*deriv f x+q*deriv (deriv f) x)| ≤
      B*U*((2*S.Q)^2+2*S.Q+1)*(S.a/H)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),div_pow]
    refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hl) (sq_nonneg S.a)).trans_eq ?_
    ring
  have h₆ : |r*c*deriv f x| ≤ B*U*((S.R^2+S.Q^2)/S.R)*(S.R*ζ/H) := by
    refine ((le_div_iff₀ hp).mpr hm).trans_eq ?_
    field_simp
  refine (abs_add_le _ _).trans ((add_le_add h₅ h₆).trans ?_)
  have hu₁ : (2*S.Q)^2+2*S.Q+1 ≤ markFactor S.R S.Q :=
    le_add_of_nonneg_right (by positivity)
  have hu₂ : (S.R^2+S.Q^2)/S.R ≤ markFactor S.R S.Q := le_add_of_nonneg_left (by positivity)
  rw [shearScale,mul_add (B*U*markFactor S.R S.Q)]
  have hbu := mul_nonneg hb hu
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₁ hbu)
    (sq_nonneg (S.a/H))) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₂ hbu)
    (by positivity : 0 ≤ S.R*ζ/H))

end Island

end Fusion.Transport
