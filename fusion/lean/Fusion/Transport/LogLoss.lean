module

public import Fusion.Transport.AxisSource

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

variable {S : Cell} {a x y R : ℝ}

theorem angle_abs (ha : 0 < a) (x : ℝ) : angle a |x| = |angle a x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (angle_nonneg ha hx)]
  · have hh : angle a x ≤ 0 := arsinh_nonpos_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx ha.le)
    rw [abs_of_nonpos hx, angle_neg, abs_of_nonpos hh]

theorem angle_small (ha : 0 < a) (x : ℝ) : |angle a x| ≤ |x|/a := by
  rw [← angle_abs ha]
  have h := self_le_sinh_iff.mpr (angle_nonneg ha (abs_nonneg x))
  rw [angle, sinh_arsinh] at h
  exact h

theorem angle_drop (ha : 0 < a) (hx : 0 < x) (hr : x ≤ R) :
    angle a R - angle a x ≤ log (R/x) := by
  have hp := hx.trans_le hr
  rw [le_log_iff_exp_le (by positivity), angle, angle, exp_sub, exp_arsinh, exp_arsinh,
    div_le_div_iff₀ (by positivity) hx]
  have he : x * √(1+(R/a)^2) ≤ R * √(1+(x/a)^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    simp only [div_eq_mul_inv]
    linarith only [pow_le_pow_left₀ hx.le hr 2]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem log_drop (ha : 0 < a) (hr : 0 < R) (hx : a ≤ x) :
    log R - log x ≤ angle a R - angle a x + 2 := by
  have hp := ha.trans_le hx
  have h₁ : log (R/a) ≤ angle a R := by
    rw [log_le_iff_le_exp (by positivity), angle, exp_arsinh]
    exact le_add_of_nonneg_right (by positivity)
  have hy : 1 ≤ x/a := (one_le_div ha).mpr hx
  have h₂ : angle a x ≤ log (3 * (x/a)) := by
    rw [le_log_iff_exp_le (by positivity), angle, exp_arsinh]
    have h : √(1+(x/a)^2) ≤ 2*(x/a) := by
      exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    linarith
  rw [log_div hr.ne' ha.ne'] at h₁
  rw [log_mul (by norm_num) (by positivity), log_div hp.ne' ha.ne'] at h₂
  linarith only [h₁,h₂,log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

def j (S : Cell) (x : ℝ) : ℝ := angle S.a x / S.N

def loss (S : Cell) (x : ℝ) : ℝ := 1 - j S x ^ 2

def blend (S : Cell) (σ x : ℝ) : ℝ :=
  if σ = 0 then 1 else (1 + σ * j S x)/2

theorem j_continuous (S : Cell) : Continuous (j S) :=
  (angle_smooth S.a).continuous.div_const _

theorem loss_continuous (S : Cell) : Continuous (loss S) :=
  continuous_const.sub ((j_continuous S).pow _)

theorem blend_continuous (S : Cell) (σ : ℝ) : Continuous (blend S σ) := by
  unfold blend
  split_ifs
  · exact continuous_const
  · exact (continuous_const.add (continuous_const.mul (j_continuous S))).div_const _

theorem j_bound (hx : |x| ≤ S.R) : |j S x| ≤ 1 := by
  rw [j, abs_div, abs_of_pos S.N_pos, div_le_one S.N_pos]
  exact angle_bound S.layer hx

theorem loss_nonneg (hx : |x| ≤ S.R) : 0 ≤ loss S x :=
  sub_nonneg.mpr (by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (j_bound hx) 2)

theorem loss_large (hx : |x| ≤ S.a*S.N/2) : 1 ≤ 2 * loss S x := by
  have hn := S.N_pos
  have ha := S.layer
  have hs : |j S x| ≤ 1/2 := by
    rw [j, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact (angle_small ha x).trans ((div_le_iff₀ ha).mpr (by linarith))
  unfold loss
  nlinarith only [sq_le_sq.mpr (hs.trans (le_abs_self _))]

theorem loss_bounds (hx : |x| ≤ S.R) :
    (1 - |j S x|) ≤ loss S x ∧ loss S x ≤ 2*(1-|j S x|) := by
  have hh := j_bound hx
  unfold loss
  rw [← sq_abs (j S x)]
  constructor
  · nlinarith [abs_nonneg (j S x)]
  · nlinarith [sq_nonneg (1 - |j S x|)]

theorem blend_bound {σ : ℝ} (hb : branch σ) (hx : |x| ≤ S.R) :
    |blend S σ x - Gate.flag σ x| ≤ loss S x := by
  by_cases h : σ = 0
  · simpa [blend,Gate.flag,h] using loss_nonneg hx
  have he : |σ| = 1 := by rcases hb with rfl | rfl | rfl <;> norm_num at *
  have hu : |σ * j S x| = |j S x| := by rw [abs_mul,he,one_mul]
  have hv := (loss_bounds hx).1
  have hp := j_bound hx
  have hx' : 0 < σ*x ↔ 0 < σ*j S x := by
    rw [j, ← mul_div_assoc, div_pos_iff_of_pos_right S.N_pos]
    rcases hb with rfl | rfl | rfl
    · simp [angle, arsinh_pos_iff, div_pos_iff_of_pos_right S.layer]
    · simp [angle]
      rw [div_lt_iff₀ S.layer, zero_mul]
    · simp
  unfold blend Gate.flag
  simp only [h,ite_false,false_or,hx']
  split
  · next hp' => rw [abs_of_pos hp'] at hu; rw [abs_le]; constructor <;> linarith
  · next hn => rw [abs_of_nonpos (not_lt.mp hn)] at hu; rw [abs_le]; constructor <;> linarith

end Axis

end Fusion.Transport
