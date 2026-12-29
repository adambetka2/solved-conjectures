module

public import Fusion.Transport.EvenMoment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ : ℝ}

def sideFactor (n : ℕ) (k x y : ℝ) : ℝ :=
  (1-k^2*(x+y)^2/2)*(exponent n-1)-k^2*(x+y)*x

def momentRate (n : ℕ) (k θ x y p q : ℝ) : ℝ :=
  exponent n*heightSq k x y*strength k θ x y*(power n x+power n y) +
    change k θ x y*(power n x-power n y) + x*p*(x^2)^n + y*q*(y^2)^n

def momentSide (n : ℕ) (k x y : ℝ) : ℝ :=
  sideFactor n k x y*(x^2)^n + sideFactor n k y x*(y^2)^n

theorem moment_run (n : ℕ) (k θ : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (moment n) z = exponent n*(momentRate n k θ z.1 z.2 (v z).1 (v z).2 +
      S.a^2*momentSide n k z.1 z.2) := by
  have he : moment n = tensor (power n) (fun _ => 1) + tensor (fun _ => 1) (power n) := by
    funext p
    simp [moment,tensor]
  rw [he,moving_add k θ v (tensor_smooth (power_smooth _) contDiff_const)
      (tensor_smooth contDiff_const (power_smooth _))]
  simp only [moving,generator_tensor k θ (power_smooth _) contDiff_const,
    generator_tensor k θ contDiff_const (power_smooth _),
    tensor_advection v (power_smooth _) contDiff_const,
    tensor_advection v contDiff_const (power_smooth _),operate,power_second]
  simp only [power_first,deriv_const',momentRate,momentSide,sideFactor,power_step]
  ring

theorem side_nonneg {x y : ℝ} (n : ℕ) (hh : k^2*(x+y)^2 ≤ 1/4) (hx : k^2*x^2 ≤ 1/4) :
    0 ≤ sideFactor n k x y := by
  have he : k^2*(x+y)*x ≤ 1/4 := by
    linarith only [hh,hx,show 0 ≤ k^2*y^2 by positivity]
  have hn : 1 ≤ exponent n - 1 := by linarith only [exponent_two n]
  have hu : 7/8 ≤ 1-k^2*(x+y)^2/2 := by linarith only [hh]
  unfold sideFactor
  linarith only [he,mul_le_mul hu hn zero_le_one (by linarith only [hu])]

theorem moment_side_nonneg (n : ℕ) (ha : admissible S k θ) (z : Rect S) :
    0 ≤ momentSide n k z.1 z.2 := by
  have he := square_charge ha.1.le ha.2.1 (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have hh := he.1.trans he.2
  have hs := curvature_radius ha z
  have hx : k^2*z.1.val^2 ≤ 1/4 := by
    linarith only [hs,show 0 ≤ k^2*z.2.val^2 by positivity]
  have hy : k^2*z.2.val^2 ≤ 1/4 := by
    linarith only [hs,show 0 ≤ k^2*z.1.val^2 by positivity]
  have hh' : k^2*(z.2.val+z.1.val)^2 ≤ 1/4 := by rw [add_comm]; exact hh
  exact add_nonneg (mul_nonneg (side_nonneg n hh hx) (by positivity))
    (mul_nonneg (side_nonneg n hh' hy) (by positivity))

theorem moment_growth {Θ ν : ℝ} {n : ℕ} {v : Flow S}
    (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hn : 6+4*ν ≤ exponent n*(1/(2*(1+Θ*(S.R^2+S.Q^2))))) (z : Rect S) :
    moment n (z.1,z.2) ≤ moving k θ v (moment n) z := by
  obtain ⟨hb,hc⟩ := shear_rate ha ht z
  have he := exponent_two n
  have he' : 0 ≤ exponent n := by linarith only [he]
  have hx := power_nonneg n z.1
  have hy := power_nonneg n z.2
  have hvx := (abs_le.mp (moment_drift (x := z.1) (y := z.2) (p := (v z).1) n hv.1
    (by linarith only [hv.2 z,sq_nonneg (v z).2]))).1
  have hvy := (abs_le.mp (moment_drift (x := z.2) (y := z.1) (p := (v z).2) n hv.1
    (by linarith only [hv.2 z,sq_nonneg (v z).1]))).1
  have h₁ := mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left hb he'))
    (add_nonneg hx hy)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hc).1 hx
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hy
  have hr : moment n (z.1,z.2) ≤ momentRate n k θ z.1 z.2 (v z).1 (v z).2 := by
    unfold moment momentRate
    linarith only [h₁,h₂,h₃,hvx,hvy]
  rw [moment_run]
  exact le_trans (le_mul_of_one_le_left (moment_nonneg _ _) (by linarith only [he] :
    1 ≤ exponent n)) (mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg hr (mul_nonneg (sq_nonneg _) (moment_side_nonneg n ha z))) he')

end Island

end Fusion.Transport
