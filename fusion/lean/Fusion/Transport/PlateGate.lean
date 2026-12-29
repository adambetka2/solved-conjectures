module

public import Fusion.Transport.CommonReport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {b c l x y Q : ℝ}

def slide (b l x : ℝ) : ℝ := 1-exp (-b*(x-l/2))

def plateGate (b l x : ℝ) : ℝ := rise 3 (slide b l x)

def sideGate (c Q y : ℝ) : ℝ := exp (-c*(Q^4-y^4))

theorem plate_smooth (b l : ℝ) : ContDiff ℝ 2 (plateGate b l) :=
  (rise_smooth le_rfl).comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp)

theorem side_smooth (c Q : ℝ) : ContDiff ℝ 2 (sideGate c Q) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow _))).exp

theorem plate_le (b l x : ℝ) : plateGate b l x ≤ 1 :=
  pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ (exp_pos _).le) zero_le_one)

theorem plate_zero (hb : 0 ≤ b) (hx : x ≤ l/2) : plateGate b l x = 0 := by
  have he : slide b l x ≤ 0 := sub_nonpos.mpr (one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) (sub_nonpos.mpr hx)))
  simp [plateGate,rise,max_eq_right he]

theorem plate_full (hb : 0 ≤ b) (hl : 0 < l) (hx : l ≤ x) :
    1-3*exp (-b*(l/2)) ≤ plateGate b l x := by
  let t := exp (-b*(x-l/2))
  have hp : t ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (by linarith only [hx,hl]))
  have he : t ≤ exp (-b*(l/2)) := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith only [hx]) (neg_nonpos.mpr hb))
  have hu : 0 ≤ slide b l x := sub_nonneg.mpr hp
  rw [plateGate,rise,max_eq_left hu]
  change _ ≤ (1-t)^3
  linarith only [he,sq_nonneg t,mul_le_mul_of_nonneg_left hp (sq_nonneg t)]

theorem slide_rate (b l x : ℝ) : HasDerivAt (slide b l) (b*exp (-b*(x-l/2))) x := by
  refine (((((hasDerivAt_id' x).sub_const (l/2)).const_mul (-b)).exp).const_sub 1).congr_deriv ?_
  ring

theorem plate_rate (b l x : ℝ) :
    deriv (plateGate b l) x = 3*rise 2 (slide b l x)*(b*exp (-b*(x-l/2))) := by
  have he := ((rise_deriv 1 (slide b l x)).comp x (slide_rate b l x)).deriv
  norm_num at he
  rw [neg_mul]
  exact he

theorem plate_curvature (b l x : ℝ) :
    deriv (deriv (plateGate b l)) x = 6*rise 1 (slide b l x)*(b*exp (-b*(x-l/2)))^2-
      b*deriv (plateGate b l) x := by
  have h₁ := ((rise_deriv 0 (slide b l x)).comp x (slide_rate b l x)).const_mul 3
  have h₂ := ((((hasDerivAt_id' x).sub_const (l/2)).const_mul (-b)).exp).const_mul b
  rw [plate_rate,funext (plate_rate b l)]
  refine (h₁.fun_mul h₂).deriv.trans ?_
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.zero_add]
  ring

theorem side_first (c Q y : ℝ) :
    HasDerivAt (sideGate c Q) (4*c*y^3*sideGate c Q y) y := by
  refine (((((hasDerivAt_id' y).fun_pow 4).const_sub (Q^4)).const_mul (-c)).exp).congr_deriv ?_
  norm_num [sideGate]
  ring

theorem side_second (c Q y : ℝ) :
    deriv (deriv (sideGate c Q)) y = 4*c*y^2*sideGate c Q y*(3+4*c*y^4) := by
  have he := ((((hasDerivAt_id' y).fun_pow 3).const_mul (4*c)).fun_mul (side_first c Q y)).deriv
  rw [show deriv (sideGate c Q) = fun t => 4*c*t^3*sideGate c Q t from
    funext fun _ => (side_first c Q _).deriv,he]
  norm_num
  ring

theorem plate_generator {D v : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ D) (hv : l/2 ≤ x → D*b ≤ v) :
    0 ≤ D*deriv (deriv (plateGate b l)) x+v*deriv (plateGate b l) x := by
  have hh : 0 ≤ rise 1 (slide b l x) := pow_nonneg (le_max_right _ _) _
  have hx : 0 ≤ deriv (plateGate b l) x := by rw [plate_rate]; unfold rise; positivity
  have hi : D*b*deriv (plateGate b l) x ≤ v*deriv (plateGate b l) x := by
    rcases le_total (l/2) x with h|h
    · exact mul_le_mul_of_nonneg_right (hv h) hx
    have he : slide b l x ≤ 0 := sub_nonpos.mpr (one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) (sub_nonpos.mpr h)))
    simp only [plate_rate,rise,max_eq_right he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_mul,le_refl]
  rw [plate_curvature]
  linarith only [hi,mul_nonneg (mul_nonneg hd hh) (sq_nonneg (b*exp (-b*(x-l/2))))]

theorem side_generate (c Q y D v : ℝ) :
    D*deriv (deriv (sideGate c Q)) y+v*deriv (sideGate c Q) y =
      (4*c*y^2*sideGate c Q y)*(D*(3+4*c*y^4)+v*y) := by
  rw [side_second,(side_first c Q y).deriv]
  ring

theorem side_small (hc : 0 ≤ c) (h : l^2 ≤ Q^2-y^2) :
    sideGate c Q y ≤ exp (-(c*Q^2*l^2)) := by
  have hh : Q^2*l^2 ≤ Q^4-y^4 := by
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg Q),
      mul_le_mul_of_nonneg_left ((sq_nonneg l).trans h) (sq_nonneg y)]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hh hc])

theorem side_generator {D v t B A : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ D) (hb : D ≤ B)
    (hc : 0 ≤ c) (he : 16*B*c*Q^2 = t) (hm : 3*B+v*y ≤ A-t*y^2)
    (ha : 0 ≤ A) (hl : 0 < l) (hq : 2*l ≤ Q) (hy : |y| ≤ Q) (hu : 8*A ≤ t*l^2) :
    D*deriv (deriv (sideGate c Q)) y+v*deriv (sideGate c Q) y ≤
      4*c*y^2*exp (-(c*Q^2*l^2))*A := by
  have hh : D*(3+4*c*y^4)+v*y ≤ A-3/4*t*y^2 := by
    have hi := mul_le_mul hb (sq_le_sq.mpr (hy.trans (le_abs_self Q))) (sq_nonneg _) (hd.trans hb)
    have hw := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ c*y^2)
    linarith only [hb,hm,hw,congrArg (fun z => z*y^2) he]
  have hp : 0 ≤ sideGate c Q y := (exp_pos _).le
  rw [side_generate]
  rcases le_total (l^2/4) (y^2) with h | h
  · have hn : D*(3+4*c*y^4)+v*y ≤ 0 := by
      linarith only [hh,hu,ha,mul_le_mul_of_nonneg_left h ht]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity)
  have hz : l^2 ≤ Q^2-y^2 := by
    linarith only [h,pow_le_pow_left₀ (by positivity : 0 ≤ 2*l) hq 2,sq_nonneg l]
  refine (mul_le_mul_of_nonneg_left
    (hh.trans (sub_le_self _ (by positivity))) (by positivity : 0 ≤ 4*c*y^2*sideGate c Q y)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (side_small hc hz) (by positivity)) ha

end Island

end Fusion.Transport
