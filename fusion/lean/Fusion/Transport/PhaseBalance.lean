module

public import Fusion.Transport.PhaseScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

theorem Admitted.inverse (h : Admitted B w z) : speed w z*smoothL w z = 1 := by
  have hh : 0 < heightSq w.1.1 z.1 z.2 := lt_of_lt_of_le (by norm_num) h.height
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.metal (norm_nonnegative hh))
  rw [speed,smoothL,smoothH,strength_eq h.metal h.height,Wave.weight_eq h.height,strength,lineWeight]
  field_simp

theorem Admitted.cancel (h : Admitted B w (x,y)) (hz : B.l^2/2 < x*y) :
    attenuationError B w (x,y) = 0 ∧ lagError B w (x,y) = 0 ∧ travelError B w (x,y) = 0 := by
  have hv := instant_rates (z := (x,y)) hz
  have he := h.inverse
  have hx := damping_rate h.depth hz w
  have hy := delay_rate h.depth hz w
  refine ⟨?_,?_,?_⟩
  · rw [attenuationError,hx,hv.1,dampRate,loss,coupling]
    linear_combination
      (w.2.1.1^2 * Geometry.normSq w.1.1 x y+w.2.1.2^2*(smoothH w (x,y)*smoothR w (x,y))*
        (x^2+y^2)^2) * he
  · dsimp only [lagError]
    rw [hx,hy,hv.1,hv.2,duration_rate hz,damping_gradient hz,tiltRate,correction,coupling]
    let c := w.2.1.2*(-2*(smoothH w (x,y)*smoothR w (x,y))*(x^2-y^2)-
      smoothChange w (x,y)*(x^2+y^2)-
      2*(smoothH w (x,y)*smoothR w (x,y))*(x^2+y^2)*dampRate w (x,y))+
      w.2.2.1*(-2*w.1.1^2*(x+y)^2-Wave.gradient w.1.1 (action B w) (x,y))
    linear_combination -c * he
  · rw [travelError,hv.1,add_neg_cancel,mul_zero]

theorem scaled_response {u v : ℝ} (h : Scaled w a u p v) (B : FlightBox) (t : ℝ) (z : ℝ × ℝ) :
    let d := damping B w
    let l := phase B w (p*u/v^2) (1/v) p t
    rate w a (v^2) u (response B w (p*u/v^2) (1/v) p t) z =
      exp (-d z)*(sin (l z)*(realCost B w a u (1/v) z+v^2*attenuationError B w z) +
        cos (l z)*(imagCost B w a u (1/v) z+v*lagError B w z+v^3*travelError B w z)) := by
  obtain ⟨x,y⟩ := z
  exact (turn_rate ((damping_smooth B).slice w) (phase_smooth B w (p*u/v^2) (1/v) p t)
    w a (v^2) u (x,y)).trans (by rw [scaled_real h,scaled_imag h])

end Dispersion

end Fusion.Transport
