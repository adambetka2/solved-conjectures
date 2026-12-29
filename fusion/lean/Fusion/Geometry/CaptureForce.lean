module

public import Fusion.Geometry.ShearCap
public import Fusion.Geometry.FieldTolerance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

open Margins

theorem shear_nonneg (ha : admissible c k θ) : 0 ≤ shearCap c k θ := by
  have hh := ha.2.2.1
  unfold shearCap Cell.diameterSq
  positivity

theorem force_nonneg (hd : d.valid) (k : ℝ) (c : Cell) (hq : 0 ≤ q) :
    0 ≤ force c d k q := by
  have h := hd.nonneg
  have hr := c.span
  have ht := c.depth
  unfold force
  positivity

theorem Margins.ready.nonneg (hc : M.ready c d k θ) (hm : M.valid)
    (ha : admissible c k θ) (hd : d.valid) : 0 ≤ d.β-d.ν := by
  have hr := hm.1
  have hs := shear_nonneg ha
  have hf := force_nonneg hd k c (side_width d.e c).1.le
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) hc.1) (Cell.gain_positive ha)

theorem gain_min (ha : admissible c k θ) (h : inBox c x y) :
    c.minimumGain k θ ≤ Island.gain k θ x y := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact (gain_range ha (⟨x,abs_le.mp hx⟩,⟨y,abs_le.mp hy⟩)).1
  rw [(axis_flip k θ y x).2.1]
  exact (gain_range ha (⟨y,abs_le.mp hy⟩,⟨x,abs_le.mp hx⟩)).1

theorem axis_force (ha : admissible c k θ) (hd : d.valid) (hw : |w-d.ω| ≤ d.ζ)
    (h : inBox c x y) (hy : |y| ≤ q) :
    |d.e*w*Island.gain k θ x y*y-c.a^2*k^2*(x+y)| ≤ force c d k q := by
  have hh := (abs_add_le x y).trans h.extent.1
  have hg := (Cell.gain_positive ha).trans_le (gain_min ha h)
  have ht := (h.regular ha le_rfl).2.2.1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,hd.1,one_mul,abs_of_pos hg,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ c.a^2*k^2),mul_comm (c.a^2)]
  exact add_le_add (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ht).trans (net_bound hw))
    hy (abs_nonneg _) hd.nonneg) (mul_le_mul_of_nonneg_left hh (by positivity))

theorem force_scale {A H u B : ℝ} (hr : 0 < r) (hx : r ≤ x) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h : u+A/r^2+H/r ≤ B) : A+H*x ≤ (B-u)*x^2 := by
  have hh : u+A/x^2+H/x ≤ B :=
    (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left hA (by positivity)
      (pow_le_pow_left₀ hr.le hx 2))) (div_le_div_of_nonneg_left hH hr hx)).trans h
  have hp := hr.trans_le hx
  have he : (A+H*x)/x^2 ≤ B-u := by
    rw [add_div,show H*x/x^2 = H/x by field_simp]
    linarith only [hh]
  exact (div_le_iff₀ (by positivity)).mp he

theorem axis_speed (ha : admissible c k θ) (hd : d.valid) (hw : |w-d.ω| ≤ d.ζ)
    (h : inBox c x y) (hy : |y| ≤ q) (b : ℝ) :
    |x*axisSpeed k θ c.a d.e b w x y-(b*Island.gain k θ x y+alongRate k θ x y)*x^2| ≤
      shearCap c k θ*x^2+force c d k q*|x| := by
  have he : x*axisSpeed k θ c.a d.e b w x y-(b*Island.gain k θ x y+alongRate k θ x y)*x^2 =
      change k θ x y*x^2+(d.e*w*Island.gain k θ x y*y-c.a^2*k^2*(x+y))*x := by
    unfold axisSpeed axisResidual
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x)]
  exact add_le_add (mul_le_mul_of_nonneg_right (axis_shear ha h) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (axis_force ha hd hw h hy) (abs_nonneg _))

theorem Margins.ready.bound (hc : M.ready c d k θ) (hm : M.valid)
    (ha : admissible c k θ) (hd : d.valid) (hb : |b-d.β| ≤ d.ν) (h : inBox c x y) :
    d.floorRate c k θ*x^2 ≤ b*Island.gain k θ x y*x^2 := by
  have he : d.β-d.ν ≤ b := by linarith only [(abs_le.mp hb).1]
  have hg := gain_min ha h
  exact mul_le_mul_of_nonneg_right (mul_le_mul he hg (Cell.gain_positive ha).le
    ((hc.nonneg hm ha hd).trans he)) (sq_nonneg _)

theorem noise_bound (c : Cell) (k θ x y : ℝ) :
    axisNoise k θ c.a x y ≤ alongRate k θ x y*x^2+c.a^2 := by
  rw [axisNoise]
  exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (by positivity)))

end Fusion.Geometry.Flight
