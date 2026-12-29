module

public import Fusion.Transport.DampedPath
public import Fusion.Transport.IslandMetric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

structure Admitted (B : FlightBox) (w : Mode) (z : ℝ × ℝ) : Prop where
  curve : 0 ≤ w.1.1
  small : w.1.1*(B.R+B.Q) ≤ 1/2
  metal : 0 ≤ w.1.2
  span : |z.1| ≤ B.R
  depth : |z.2| ≤ B.Q

theorem Admitted.height (h : Admitted B w z) :
    1/4 ≤ heightSq w.1.1 z.1 z.2 :=
  le_trans (by norm_num : (1:ℝ)/4 ≤ 3/4) (height_range h.curve h.small h.span h.depth).1

theorem strength_eq (hθ : 0 ≤ w.1.2) (hh : 1/4 ≤ heightSq w.1.1 z.1 z.2) :
    smoothR w z = strength w.1.1 w.1.2 z.1 z.2 := by
  have hn := norm_nonnegative (lt_of_lt_of_le (by norm_num) hh)
  rw [smoothR,Wave.floor_eq one_pos (le_add_of_nonneg_right (mul_nonneg hθ hn)),strength]

theorem damp_eq (hθ : 0 ≤ w.1.2) (hh : 1/4 ≤ heightSq w.1.1 z.1 z.2) :
    dampRate w z = attenuation w z := by
  rw [dampRate,smoothL,Wave.weight_eq hh,strength_eq hθ hh]
  rfl

theorem Admitted.density (h : Admitted B w z) :
    dampRate w z = attenuation w z := damp_eq h.metal h.height

theorem Admitted.change (h : Admitted B w z) :
    smoothChange w z = Island.change w.1.1 w.1.2 z.1 z.2 := by
  simp only [smoothChange,strength_eq h.metal h.height,Island.change,smoothH]

theorem Admitted.active (h : Admitted B w (x,y)) (hz : B.l^2/2 ≤ x*y) :
    action B w =ᶠ[𝓝 (x,y)] along B.R (attenuation w) := by
  have hi : w.1.1*Wave.reach B.R (x,y) < 3/4 := by
    have hx : |x| ≤ B.R := h.span
    have hy : |y| ≤ B.Q := h.depth
    simp only [Wave.reach,max_eq_left hx,max_eq_left ((div_le_one B.span).mpr hx),mul_one]
    linarith only [h.small,mul_le_mul_of_nonneg_left hy h.curve]
  have hc : Continuous (fun z : ℝ × ℝ => w.1.1*Wave.reach B.R z) := by unfold Wave.reach; fun_prop
  have hh : Continuous (fun z : ℝ × ℝ => |z.1|) := continuous_fst.abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hi),
    (hh.continuousAt (x := (x,y))).eventually (lt_mem_nhds (Wave.entrance_lt h.depth hz))] with z a b
  have ht : Wave.entrance B < |z.1| := b
  have hn := abs_pos.mp ((Wave.entrance_pos B).trans ht)
  rw [action,travel,Wave.horizon_eq ht.le,along,Flight.path,log_abs]
  apply intervalIntegral.integral_congr
  intro t hx'
  exact damp_eq h.metal (Wave.reach_height B.span hn h.curve (le_of_lt a) hx')

theorem Admitted.tilt (h : Admitted B w (x,y)) (hz : B.l^2/2 ≤ x*y) :
    tiltRate B w (x,y) = lag B.R w (x,y) := by
  rw [tiltRate,Wave.gradient_same (h.active hz),smoothL,Wave.weight_eq h.height,
    h.change,h.density,strength_eq h.metal h.height]
  rfl

theorem Admitted.delay (h : Admitted B w (x,y)) (hz : B.l^2/2 ≤ x*y) :
    shift B w (x,y) = along B.R (lag B.R w) (x,y) := by
  have ht := Wave.entrance_lt h.depth hz
  have hn := abs_pos.mp ((Wave.entrance_pos B).trans ht)
  rw [shift,travel,Wave.horizon_eq ht.le,along,Flight.path,log_abs]
  apply intervalIntegral.integral_congr
  intro t hu
  rw [uIcc_of_le (log_distance h.span hn)] at hu
  obtain ⟨hl,hr⟩ := orbit_inside B.span h.depth hn hu
  have hz' : B.l^2/2 ≤ x*exp t*(y*exp (-t)) := by rwa [flow_label]
  exact Admitted.tilt ⟨h.curve,h.small,h.metal,hr,hl⟩ hz'

end Dispersion

end Fusion.Transport
