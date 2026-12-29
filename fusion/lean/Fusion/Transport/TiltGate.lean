module

public import Fusion.Transport.TiltRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry CellTest

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K p b t x : ℝ} {u : Test} {g f : ℝ → ℝ}

def stop (x : ℝ) : ℝ := 1-plateGate (-1) 0 x

theorem stop_smooth : ContDiff ℝ 2 stop := contDiff_const.sub (plate_smooth _ _)

theorem stop_full (hx : 0 ≤ x) : stop x = 1 := by
  have he : slide (-1) 0 x ≤ 0 := by
    simpa [slide] using (sub_nonpos.mpr (one_le_exp_iff.mpr hx) : 1-exp x ≤ 0)
  simp [stop,plateGate,rise,max_eq_right he]

theorem stop_le {y : ℝ} (h : x ≤ y) : stop x ≤ min 1 (3*exp y) := by
  refine le_min (sub_le_self _ (pow_nonneg (le_max_right _ _) _)) ?_
  rcases le_total 0 x with hx|hx
  · rw [stop_full hx]
    linarith only [one_le_exp_iff.mpr (hx.trans h)]
  have he := exp_le_one_iff.mpr hx
  have hp : 0 ≤ 1-exp x := by linarith only [he]
  simp only [stop,plateGate,slide,neg_neg,zero_div,sub_zero,one_mul,rise,max_eq_left hp]
  linarith only [exp_le_exp.mpr h,mul_le_mul_of_nonneg_left he (sq_nonneg (exp x)),
    sq_nonneg (exp x)]

theorem stop_first (x : ℝ) :
    deriv stop x = -deriv (plateGate (-1) 0) x :=
  ((((plate_smooth (-1) 0).differentiable (by decide)) x).hasDerivAt.const_sub 1).deriv

theorem stop_rates (x : ℝ) : 0 ≤ deriv stop x ∧ deriv (deriv stop) x ≤ deriv stop x := by
  rw [stop_first,funext stop_first,show (fun x => -deriv (plateGate (-1) 0) x) = -deriv (plateGate (-1) 0) from rfl,
    deriv.neg,plate_curvature]
  constructor
  · rw [plate_rate]
    have hn : 0 ≤ rise 2 (slide (-1) 0 x) := pow_nonneg (le_max_right _ _) _
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le))
  have hn : 0 ≤ rise 1 (slide (-1) 0 x) := pow_nonneg (le_max_right _ _) _
  linarith only [mul_nonneg hn (sq_nonneg (-1*exp (-(-1)*(x-0/2))))]

theorem moving_profile (k θ : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f)
    (z : Rect S) :
    moving k θ v (fun p => f (u p)) z =
      deriv f (u (point z))*moving k θ v u z + deriv (deriv f) (u (point z))*dissipation k θ u z := by
  have ho : orbit z.1 z.2 (fun p => f (u p)) =
      fun s => f (orbit z.1 z.2 u s) := rfl
  have hd (i : ℝ) : diagonal z.1 z.2 i (fun p => f (u p)) =
      fun s => f (diagonal z.1 z.2 i u s) := rfl
  have hs : orbit z.1 z.2 u 0 = u (point z) := by simp [orbit,point]
  have ht (i : ℝ) : diagonal z.1 z.2 i u 0 = u (point z) := by simp [diagonal,point]
  have path {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :=
    composition_rates hf (fun t => (hg.differentiable (by decide) t).hasDerivAt)
      (((deriv_smooth hg).differentiable one_ne_zero 0).hasDerivAt)
  have hm := path (orbit_smooth hu z.1 z.2)
  have he (i : ℝ) := path (diagonal_smooth hu z.1 z.2 i)
  simp only [moving,generator,parallel,perpendicular,advection,dissipation,ho,hd,hm.1,hm.2,
    (he _).1,(he _).2,hs,ht]
  ring

theorem tilt_stop (ha : admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hp : 0 < p) (t : ℝ)
    (hc : tiltPrice S.R S.Q Ω K p b ≤ p*β*gainFloor S.R S.Q Θ) (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (fun w => stop (tiltField S e p b t w)) z ≤ 0 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hh : 0 ≤ heightSq k z.1 z.2 := le_trans (by norm_num) (height_range ha.1.le ha.2.1 hx hy).1
  have hg := gain_floor_pos S.R S.Q (ha.2.2.1.trans ht)
  have hj : 0 ≤ alongRate k θ z.1 z.2 := hg.le.trans (axis_regular ha ht hx hy).1
  have hd : 0 ≤ dissipation k θ (tiltField S e p b t) z := by
    unfold dissipation
    unfold alongRate at hj
    positivity
  have hb := hf.2.1
  have hr := (tilt_rate ha ht hk hf hp t hc z).trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by positivity))
  obtain ⟨hl,hu⟩ := stop_rates (tiltField S e p b t (point z))
  rw [moving_profile k θ _ (tilt_smooth _ _ _ _ _) stop_smooth]
  linarith only [mul_le_mul_of_nonneg_right hu hd,mul_nonpos_of_nonneg_of_nonpos hl hr]

theorem tilt_exp (ha : admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hp : 0 < p) (t : ℝ)
    (hc : tiltPrice S.R S.Q Ω K p b ≤ p*β*gainFloor S.R S.Q Θ) (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (fun w => exp (tiltField S e p b t w)) z ≤
      -(p*β*gainFloor S.R S.Q Θ)*((z.1.val^2+z.2.val^2)*exp (b*(z.1.val*z.2.val)-t)) := by
  have hg := gain_floor_pos S.R S.Q (ha.2.2.1.trans ht)
  have hb := hf.2.1
  have hs := (stream_range hf.1 (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  have he : exp (b*(z.1.val*z.2.val)-t) ≤ exp (tiltField S e p b t (point z)) :=
    exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hp.le hs))
  rw [moving_profile k θ _ (tilt_smooth _ _ _ _ _) contDiff_exp,Real.deriv_exp,Real.deriv_exp,← mul_add]
  refine (mul_le_mul_of_nonneg_left (tilt_rate ha ht hk hf hp t hc z) (exp_pos _).le).trans ?_
  rw [mul_comm (exp _),mul_assoc]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left he (by positivity))
    (neg_nonpos.mpr (by positivity))

end Island

end Fusion.Transport
