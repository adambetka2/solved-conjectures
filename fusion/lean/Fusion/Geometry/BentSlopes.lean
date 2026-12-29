module

public import Fusion.Geometry.Bending
public import Fusion.Geometry.Fringe
public import Fusion.Geometry.Leg

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Source

open Set Real Transport

variable {c : Cell} {k x y : ℝ}

def chartInterval (c : Cell) := Icc (c.d - (c.w + c.b)) (c.d + (c.w + c.b))

def inputX (c : Cell) (k x : ℝ) := bentX k x (c.sourceY x)

def inputY (c : Cell) (k x : ℝ) := bentY k x (c.sourceY x)

theorem inside_iff : x ∈ chartInterval c ↔ |x - c.d| ≤ c.w + c.b := by
  rw [chartInterval, mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem chart_range (hx : |x - c.d| ≤ c.w + c.b) :
    |x + c.sourceY x| ≤ c.R + c.Q := by
  obtain ⟨hl,hu⟩ := c.in_cell hx
  exact (abs_add_le _ _).trans (add_le_add hl hu)

theorem angle_range (hk : 0 < k) (hc : k * (c.R + c.Q) ≤ 1 / 2)
    (hx : |x - c.d| ≤ c.w + c.b) :
    1 / 2 ≤ cos (k * (x + c.sourceY x)) := by
  have ha : |k * (x + c.sourceY x)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (chart_range hx) hk.le).trans hc
  have he := sq_le_sq.mpr (ha.trans (le_abs_self _))
  linarith only [he,one_sub_sq_div_two_le_cos (x := k * (x + c.sourceY x))]

theorem bend_speed (c : Cell) (x : ℝ) (hk : 0 < k) :
    HasDerivAt (fun t => bend k t (c.sourceY t))
      ((cos (k * (x + c.sourceY x)) - 1) * (1 - c.m) / 2) x := by
  have hy : HasDerivAt c.sourceY (-c.m) x := by
    simpa only [mul_one] using! ((((hasDerivAt_id' x).sub_const c.d).const_mul c.m).const_sub c.c)
  have ht := (hasDerivAt_id' x).add hy
  convert (((ht.const_mul k).sin.div_const k).sub ht).div_const 2 using 1
  · rfl
  · simp only [Pi.add_apply]
    field_simp
    ring

theorem inputX_cont (c : Cell) (k : ℝ) : Continuous (inputX c k) := by
  unfold inputX bentX bend Cell.sourceY
  fun_prop

theorem inputY_cont (c : Cell) (k : ℝ) : Continuous (inputY c k) := by
  unfold inputY bentY bend Cell.sourceY
  fun_prop

theorem input_slopes (hm : 0 < c.m) (hs : c.m < 1) (hk : 0 < k)
    (hc : k * (c.R + c.Q) ≤ 1 / 2)
    (hx : x ∈ chartInterval c) (hy : y ∈ chartInterval c) (hl : x ≤ y) :
    1 / 2 * (y - x) ≤ inputX c k y - inputX c k x ∧
    inputY c k y - inputY c k x ≤ -c.m * (y - x) := by
  have hd (t : ℝ) : HasDerivAt c.sourceY (-c.m) t := by
    simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const c.d).const_mul c.m).const_sub c.c)
  have ex (t : ℝ) : HasDerivAt (inputX c k)
      (1 + (cos (k * (t + c.sourceY t)) - 1) * (1 - c.m) / 2) t :=
    (hasDerivAt_id' t).add (bend_speed c t hk)
  have ey (t : ℝ) : HasDerivAt (inputY c k)
      (-c.m + (cos (k * (t + c.sourceY t)) - 1) * (1 - c.m) / 2) t :=
    (hd t).add (bend_speed c t hk)
  constructor
  · refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
      (inputX_cont c k).continuousOn
      (fun z _ => (ex z).differentiableAt.differentiableWithinAt) ?_ x hx y hy hl
    intro z hz
    rw [(ex z).deriv]
    have ha := angle_range hk hc (inside_iff.mp (interior_subset hz))
    nlinarith
  · refine (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
      (inputY_cont c k).continuousOn
      (fun z _ => (ey z).differentiableAt.differentiableWithinAt) ?_ x hx y hy hl
    intro z _
    rw [(ey z).deriv]
    nlinarith [cos_le_one (k * (z + c.sourceY z))]

end Fusion.Geometry.Source
