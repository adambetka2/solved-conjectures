module

public import Fusion.Geometry.CaptureForce
public import Fusion.Geometry.ReceiverTrace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

open Margins

def sideTest (m : ℕ) (q x : ℝ) : ℝ := x^m/q^m

theorem side_regular (m : ℕ) (q : ℝ) : ContDiff ℝ 2 (sideTest m q) :=
  (contDiff_id.pow m).div_const _

theorem side_derivative (m : ℕ) (q : ℝ) :
    deriv (sideTest m q) = fun t => m*t^(m-1)/q^m := by
  funext t
  unfold sideTest
  simpa only [mul_one] using (((hasDerivAt_id' t).fun_pow m).div_const (q^m)).deriv

theorem side_rate_form {m : ℕ} (hm : 4 ≤ m) (q x y a k θ e b w : ℝ) :
    axisRate k θ a e (-b) w (sideTest m q) x y =
      (m:ℝ)/q^m*x^(m-2)*(((m:ℝ)-1)*axisNoise k θ a x y +
        x*axisSpeed k θ a e (-b) w x y) := by
  have hh := ((((hasDerivAt_id' x).fun_pow (m-1)).const_mul (m:ℝ)).div_const (q^m)).deriv
  simp only [mul_one,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,show m-1-1=m-2 by omega] at hh
  rw [axisRate,side_derivative,hh,show m-1=m-2+1 by omega]
  simp only [pow_succ x (m-2)]
  ring

theorem side_moment {m : ℕ} (hm : 4 ≤ m) (he : Even m) (x : ℝ) :
    x^(m-2) = |x|^(m-4)*x^2 := by
  have hd : Even (m-4) := by
    obtain ⟨i,hi⟩ := he
    exact ⟨i-2,by omega⟩
  rw [hd.pow_abs,← pow_add,show m-4+2=m-2 by omega]

theorem side_weight (ha : admissible c k θ) (hd : d.valid) (hm : M.valid)
    (hc : M.ready c d k θ) (hb : |b-d.β| ≤ d.ν) (hw : |w-d.ω| ≤ d.ζ)
    (h : inBox c x y) (hy : |y| ≤ reach c d.e) :
    ((M.m:ℝ)-1)*axisNoise k θ c.a x y+x*axisSpeed k θ c.a d.e (-b) w x y ≤
    ((M.m:ℝ)+shearCap c k θ-d.floorRate c k θ)*x^2+
      force c d k (reach c d.e)*|x|+((M.m:ℝ)-1)*c.a^2 := by
  have hv := (abs_le.mp (axis_speed ha hd hw h hy (-b))).2
  obtain ⟨_,hl,hu,_⟩ := h.regular ha le_rfl
  have hm' : (4:ℝ) ≤ M.m := by exact_mod_cast hm.2.2.2.2.2.1
  have ht := mul_le_mul_of_nonneg_right (hl.trans hu) (by positivity : 0 ≤ (M.m:ℝ)*x^2)
  have he := mul_le_mul_of_nonneg_left (noise_bound c k θ x y)
    (by linarith only [hm'] : 0 ≤ (M.m:ℝ)-1)
  linarith only [hv,ht,he,hc.bound hm ha hd hb h]

def Margins.fee (M : Margins) (c : Cell) (d : DriveRange) (k : ℝ) : ℝ :=
  (M.m:ℝ)/(sideWidth c d.e)^M.m * M.r^(M.m-4) *
    (force c d k (reach c d.e)*M.r+(M.m-1:ℝ)*c.a^2)

theorem side_rate (ha : admissible c k θ) (hd : d.valid) (hm : M.valid)
    (hc : M.ready c d k θ) (hb : |b-d.β| ≤ d.ν) (hw : |w-d.ω| ≤ d.ζ)
    (h : inBox c x y) (hy : |y| ≤ reach c d.e) :
    axisRate k θ c.a d.e (-b) w (sideTest M.m (sideWidth c d.e)) x y ≤
      M.fee c d k*(x^2+y^2) := by
  have hn := hm.2.2.2.2.2.1
  have he := hm.2.2.2.2.2.2
  have h₀ : (4:ℝ) ≤ M.m := by exact_mod_cast hn
  have hp : (0:ℝ) ≤ M.m-1 := by linarith only [h₀]
  have hr := hm.2.2.1
  have hq := (side_width d.e c).1
  have hf := force_nonneg hd k c (reach_pos c d.e).le
  have hw' := side_weight ha hd hm hc hb hw h hy
  rw [side_rate_form hn,side_moment hn he]
  unfold Margins.fee
  rcases le_total M.r |x| with hx | hx
  · have hh := force_scale hr hx (by positivity) hf hc.2
    rw [sq_abs] at hh
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hw'.trans
      (by linarith only [hh]))).trans (by positivity)
  have hc' : (M.m:ℝ)+shearCap c k θ ≤ d.floorRate c k θ := by
    refine le_trans (le_add_of_nonneg_right ?_) (le_trans (le_add_of_nonneg_right ?_) hc.2)
    all_goals positivity
  have hu := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc') (sq_nonneg x)
  have hv := hw'.trans (add_le_add (le_trans (add_le_add hu
    (mul_le_mul_of_nonneg_left hx hf)) (zero_add _).le) le_rfl)
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  have hi := pow_le_pow_left₀ (abs_nonneg _) hx (M.m-4)
  have ht := mul_le_mul hi (le_add_of_nonneg_right (sq_nonneg y)) (sq_nonneg x) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (M.m:ℝ)/(sideWidth c d.e)^M.m)) (by positivity))
  exact le_of_eq (by ring)

end Fusion.Geometry.Flight
