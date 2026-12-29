module

public import Fusion.Geometry.CaptureForce
public import Fusion.Geometry.CaptureSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

open Margins

theorem inlet_speed (ha : admissible c k θ) (hd : d.valid) (hm : M.valid)
    (hc : M.ready c d k θ) (hb : |b-d.β| ≤ d.ν) (hw : |w-d.ω| ≤ d.ζ)
    (h : inBox c x y) (hy : |y| ≤ sideWidth c d.e) (hx : M.α ≤ x) :
    (M.n+1:ℝ)*axisNoise k θ c.a x y ≤ x*axisSpeed k θ c.a d.e b w x y := by
  have hn : 0 ≤ (M.n:ℝ) := Nat.cast_nonneg _
  have hf := force_scale hm.1 hx (by positivity)
    (force_nonneg hd k c (side_width d.e c).1.le) hc.1
  have hv := (abs_le.mp (axis_speed ha hd hw h hy b)).1
  rw [abs_of_pos (hm.1.trans_le hx)] at hv
  obtain ⟨_,hl,hu,_⟩ := h.regular ha le_rfl
  have hp := mul_le_mul_of_nonneg_right (hl.trans hu)
    (by positivity : 0 ≤ (M.n:ℝ)*x^2)
  have he := mul_le_mul_of_nonneg_left (noise_bound c k θ x y)
    (by positivity : 0 ≤ (M.n:ℝ)+1)
  linarith only [hf,hv,hp,he,hc.bound hm ha hd hb h]

theorem inlet_rate (ha : admissible c k θ) (hd : d.valid) (hm : M.valid)
    (hc : M.ready c d k θ) (hb : |b-d.β| ≤ d.ν) (hw : |w-d.ω| ≤ d.ζ)
    (h : inBox c x y) (hy : |y| ≤ sideWidth c d.e) :
    0 ≤ axisRate k θ c.a d.e b w (inlet M.α M.n) x y := by
  rcases le_or_gt M.α x with hx | hx
  · have hh := hm.1.trans_le hx
    have hu := inlet_speed ha hd hm hc hb hw h hy hx
    obtain ⟨hf,hf'⟩ := inlet_curve hm.1 M.n hx
    have hn := (h.cap ha le_rfl).1
    apply nonneg_of_mul_nonneg_right _ hh
    unfold axisRate
    linarith only [mul_nonneg hn hf',mul_le_mul_of_nonneg_right hu hf]
  have he : inlet M.α M.n =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hx] with z hz
    exact inlet_zero hm.1 M.n hz.le
  rw [axisRate,he.deriv.deriv_eq,he.deriv_eq]
  simp

end Fusion.Geometry.Flight
