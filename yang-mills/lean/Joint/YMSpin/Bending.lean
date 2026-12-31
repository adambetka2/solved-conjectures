import Packet

noncomputable section
set_option autoImplicit false
namespace YM.Bending

theorem kinetic (dg s g y dy : ℝ) :
    dg*s+g*s^2- (dg*(s+y)+g*(dy-y^2+(s+y)^2)) =
      -(dg*y+g*(dy+2*s*y)) := by ring

theorem squared_error {x a b : ℝ} (hx : 0 < x)
    (loss : x^5 ≤ 2*a*x^3+b*x^4) :
    x^2 ≤ 2*a + b*x := by
  apply le_of_mul_le_mul_right _ (show 0 < x^3 by positivity)
  linarith only [loss]

theorem integration {x a b : ℝ} (hx : 0 < x)
    (loss : x^5 ≤ 2*a*x^3+b*x^4) :
    x^2 ≤ 4*a+b^2 := by
  nlinarith only [squared_error hx loss,sq_nonneg (x-b)]

theorem square_telescope (q p k w : ℝ) :
    (q-p)/4+(p+k+2*w)/4 = (q+k+2*w)/4 := by ring

def dist2 (u a z : ℝ) := u^2+a^2+z^2

def contractions (u a z : ℝ) :=
  let d := u^2-a^2-z^2
  (d+2*a^2)^2+(d+2*z^2)^2+d^2-2*(2*a*z)^2
    +2*(2*u*z)^2-2*(2*u*a)^2

theorem tensor (u a z : ℝ) :
    contractions u a z =
      3*dist2 u a z ^ 2 - 16*a^2*dist2 u a z+16*a^4 := by
  unfold contractions dist2
  ring

theorem normal (u z : ℝ) (hu : 0 < u) :
    -3*(3*(-4:ℝ)/(dist2 u 0 z)^5-16/(dist2 u 0 z)^5)*2 =
      168/(u^2+z^2)^5 := by
  have hp : 0 < u^2+z^2 := by positivity
  simp only [dist2,zero_pow (by decide : 2 ≠ 0),add_zero]
  field_simp
  ring

theorem profile (u z : ℝ) (hu : 0 < u) :
    (168/(u^2+z^2)^5)/(168/(u^2)^5)=1/(1+z^2/u^2)^5 := by
  have hp : 0 < u^2+z^2 := by positivity
  field_simp

def residual (x : ℝ) := 1-(1+6*x)/(1+x)^6

theorem tangent {x : ℝ} (hx : 0 ≤ x) :
    1-1/(1+x)^5-5*x/(1+x)^6 = residual x := by
  unfold residual
  have hp : 0 < 1+x := by positivity
  field_simp
  ring

theorem residual_pos {x : ℝ} (hx : 0 < x) :
    0 < residual x ∧ residual x < 1 := by
  unfold residual
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < x^2 by positivity,show 0 < x^3 by positivity,
      show 0 < x^4 by positivity,show 0 < x^5 by positivity,show 0 < x^6 by positivity]
  · linarith only [show 0 < (1+6*x)/(1+x)^6 by positivity]

end YM.Bending

#print axioms YM.Bending.kinetic
#print axioms YM.Bending.squared_error
#print axioms YM.Bending.integration
#print axioms YM.Bending.square_telescope
#print axioms YM.Bending.tensor
#print axioms YM.Bending.normal
#print axioms YM.Bending.profile
#print axioms YM.Bending.tangent
#print axioms YM.Bending.residual_pos
