import Visible
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace QRF.Sphere

def flux (a l b s u z p : ℝ) :=
  ((3*s-a*u)*(l*s+b*u)+u*(-l+2*b*s))*z^2-2*u*(l*s+b*u)*z*p

def op (a s u z p : ℝ) := -u*p+(3*s-a*u)*z

def ang (s u z p : ℝ) := (u*p-s*z)^2+2*z^2

theorem radial_identity (a s u z p : ℝ) :
    (op a s u z p)^2-3*(u*z^2)-flux a 3 (-3*a/5) s u z p =
      u^2*((p+2*a/5*z)^2+6*a^2/25*z^2) := by
  unfold op flux
  ring

theorem angular_identity (a s u z p : ℝ) (hu : u=1-s^2) :
    ang s u z p - 3*(u*z^2)-flux a 1 (a/5) s u z p =
      u^2*((p+a/5*z)^2+4*a^2/25*z^2) := by
  subst u
  unfold ang flux
  ring

theorem variance {m v : ℝ} (h : 3*v ≤ 1-(v+m^2)) : v ≤ 1/4 := by
  nlinarith [sq_nonneg m]

theorem derivative {β u v vder : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1/4)
    (h : vder^2 ≤ β^2*u*v) : 4*vder^2 ≤ β^2*u := by
  linarith only [h,mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg β) hu)]

theorem conditional_angle {β r : ℝ} (h : r^2 < 1)
    (ineq : 12*r^2*(1-r^2) ≤ β^2*(1-r^2)) : 12*r^2 ≤ β^2 :=
  le_of_mul_le_mul_right ineq (sub_pos.mpr h)

end QRF.Sphere

#print axioms QRF.Sphere.radial_identity
#print axioms QRF.Sphere.angular_identity
#print axioms QRF.Sphere.variance
#print axioms QRF.Sphere.derivative
#print axioms QRF.Sphere.conditional_angle
