module

public import Fusion.Transport.WavePath

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {k θ x y t : ℝ} {S : Cell}

def reach (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  max R |z.1| + |z.2| *max 1 (|z.1|/R)

theorem path_reach {R : ℝ} (hr : 0 < R) (hx : x ≠ 0)
    (ht : t ∈ uIcc 0 (log R-log x)) :
    |x*exp t + y*exp (-t)| ≤ reach R (x,y) := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  · rcases mem_uIcc.mp ht with h|h
    · have he := exp_le_exp.mpr h.2
      rw [exp_sub,exp_log hr,exp_log_eq_abs hx] at he
      rw [mul_comm]
      exact le_max_of_le_left ((le_div_iff₀ (abs_pos.mpr hx)).mp he)
    exact le_max_of_le_right (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr h.2))
  · rcases mem_uIcc.mp ht with h|h
    · exact le_max_of_le_left (exp_le_one_iff.mpr (neg_nonpos.mpr h.1))
    have he := exp_le_exp.mpr (neg_le_neg h.1)
    rw [neg_sub,exp_sub,exp_log_eq_abs hx,exp_log hr] at he
    exact le_max_of_le_right he

theorem reach_height {R : ℝ} (hr : 0 < R) (hx : x ≠ 0) (hk : 0 ≤ k)
    (hv : k*reach R (x,y) ≤ 3/4) (ht : t ∈ uIcc 0 (log R-log x)) :
    1/4 ≤ heightSq k (x*exp t) (y*exp (-t)) := by
  have he := (mul_le_mul_of_nonneg_left (path_reach (y := y) hr hx ht) hk).trans hv
  have hh := pow_le_pow_left₀ (mul_nonneg hk (abs_nonneg _)) he 2
  rw [mul_pow,sq_abs] at hh
  unfold heightSq
  linarith only [hh]

theorem entrance_lt (hy : |y| ≤ B.Q) (hz : B.l^2/2 ≤ x*y) : entrance B < |x| := by
  have he : x*y ≤ |x| *B.Q :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  have hl := B.pad
  rw [entrance,div_lt_iff₀ (mul_pos (by norm_num) B.depth)]
  linarith only [he,hz,sq_pos_of_pos hl]

theorem damp_near (hb : B.contains S k θ) (hx : |x| ≤ B.R) (hy : |y| ≤ B.Q)
    (hz : B.l^2/2 ≤ x*y) :
    damp B (k,θ) =ᶠ[𝓝 (x,y)] spreadPath B.R k θ := by
  have hv := hb.2.2.2.1
  have hi : k*reach B.R (x,y) < 3/4 := by
    have hh := hv.2.1
    rw [hb.1,hb.2.1] at hh
    simp only [reach,max_eq_left hx,max_eq_left ((div_le_one B.span).mpr hx),mul_one]
    linarith only [hh,mul_le_mul_of_nonneg_left hy hv.1.le]
  have hc : Continuous (fun z : ℝ × ℝ => k*reach B.R z) := by unfold reach; fun_prop
  have hh : Continuous (fun z : ℝ × ℝ => |z.1|) := continuous_fst.abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hi),
    (hh.continuousAt (x := (x,y))).eventually (lt_mem_nhds (entrance_lt hy hz))] with z h h'
  have ht : entrance B < |z.1| := h'
  have hn := abs_pos.mp ((entrance_pos B).trans ht)
  rw [damp,horizon_eq ht.le,spreadPath,Flight.path,log_abs]
  apply intervalIntegral.integral_congr
  intro t hx'
  rw [orbit,spread,weight_eq (reach_height B.span hn hv.1.le (le_of_lt h) hx')]

theorem damp_active (B : FlightBox) (k θ : ℝ) (hy : |y| ≤ B.Q) (hz : B.l^2/2 < x*y) :
    Flight.primitive B (spread (k,θ)) =ᶠ[𝓝 (x,y)] damp B (k,θ) := by
  have hc : Continuous (fun z : ℝ × ℝ => z.1*z.2) := continuous_fst.mul continuous_snd
  have hh : Continuous (fun z : ℝ × ℝ => |z.1|) := continuous_fst.abs
  have he := (Flight.terminal_near hy (by linarith [sq_nonneg B.l] : B.l^2/4 ≤ x*y)).2
  filter_upwards [(hc.continuousAt (x := (x,y))).eventually (lt_mem_nhds hz),
    (hh.continuousAt (x := (x,y))).eventually (lt_mem_nhds (entrance_lt hy hz.le)),
    he.comp_tendsto (continuous_fst.continuousAt (x := (x,y))).tendsto] with z h h' he'
  have ht : entrance B < |z.1| := h'
  change Flight.terminal B z.1 = log B.R-log z.1 at he'
  rw [Flight.primitive,Flight.window_open (le_of_lt h),one_mul,damp,he',horizon_eq ht.le]

theorem gradient_same {u v : Test} (h : u =ᶠ[𝓝 (x,y)] v) (k : ℝ) :
    gradient k u (x,y) = gradient k v (x,y) := by
  have hd (i : ℝ) : diagonal x y i u =ᶠ[𝓝 0] diagonal x y i v := by
    have hc : Continuous (fun t : ℝ => (x+t,y+i*t)) := by fun_prop
    have hh : Tendsto (fun t : ℝ => (x+t,y+i*t)) (𝓝 0) (𝓝 (x,y)) := by
      simpa using hc.continuousAt (x := 0) |>.tendsto
    exact h.comp_tendsto hh
  rw [gradient,gradient,(hd 1).deriv_eq,(hd (-1)).deriv_eq]

end Wave

end Fusion.Transport
