import Path

noncomputable section
set_option autoImplicit false
namespace YM.Band
open Fourth

def major4 (t : ℝ) :=
  (155*t^3+49203*t^2+590085*t+1518237)/(192*(t+3)^3)
def slope : ℝ := 1927/33075

theorem major4_at :
    major4 0 = 56231/192 := by
  norm_num [major4]

theorem major4_derivative :
    (3*1518237-3*590085:ℝ)/(192*3^4) = 4297/24 ∧ (4297/24:ℝ) < 180 := by
  norm_num

theorem sixth_budget :
    residualMajor (1/100)-major4 0*(1/100)^4 ≤ 31303*(1/100:ℝ)^6 := by
  rw [major4_at]
  linarith only [quota]

theorem uniform_taylor {t : ℝ} (ht : 0 ≤ t) :
    |uniform (6-t)-71/1260+slope*t| ≤ t^2 := by
  have ha : 0 < 3+t := by linarith
  have hb : 0 < 7+t := by linarith
  have hc : 0 < 10+t := by linarith
  have he : uniform (6-t)-71/1260+slope*t =
      t^2*((1927*t^2+36370*t+168942)/(33075*(3+t)*(7+t)*(10+t))) := by
    unfold uniform off cost slope
    rw [show (9:ℝ)-(6-t)=3+t by ring, show (13:ℝ)-(6-t)=7+t by ring,
        show (16:ℝ)-(6-t)=10+t by ring]
    field_simp
    ring
  rw [he,abs_of_nonneg (by positivity)]
  have he' : (1927*t^2+36370*t+168942)/(33075*(3+t)*(7+t)*(10+t)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ t^3 by positivity]
  exact mul_le_of_le_one_right (sq_nonneg _) he'

theorem size {b t : ℝ} (hb : |b| ≤ 1/100)
    (hs : |t-71/210*b^2| ≤ 1777*b^4) : t ≤ 13/25*b^2 := by
  have hp : b^2 ≤ (1/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  linarith only [(abs_le.mp hs).2,mul_le_mul_of_nonneg_right hp (sq_nonneg b),sq_nonneg b]

theorem sixth {b t u v : ℝ} (hb : |b| ≤ 1/100) (ht : 0 ≤ t)
    (hs : |t-71/210*b^2| ≤ 1777*b^4)
    (quartic : -6*(v-slope*(71/210)) = m4) (lip : |u-v| ≤ 180*t)
    (eq : |t/6-b^2*uniform (6-t)-b^4*u| ≤ 31303*b^6) :
    |(6-t)-(6-71/210*b^2+m4*b^4)| ≤ 190000*b^6 := by
  have hp := size hb hs
  have ht2 : t^2 ≤ (13/25*b^2)^2 := pow_le_pow_left₀ ht hp 2
  have h1 := mul_le_mul_of_nonneg_left ((uniform_taylor ht).trans ht2) (sq_nonneg b)
  have h2 := mul_le_mul_of_nonneg_left (lip.trans
      (mul_le_mul_of_nonneg_left hp (by norm_num))) (show 0 ≤ b^4 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hs (show 0 ≤ slope*b^2 by unfold slope; positivity)
  rw [← abs_of_nonneg (sq_nonneg b),← abs_mul,abs_of_nonneg (sq_nonneg b)] at h1
  rw [← abs_of_nonneg (show 0 ≤ b^4 by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ b^4 by positivity)] at h2
  rw [← abs_of_nonneg (show 0 ≤ slope*b^2 by unfold slope; positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ slope*b^2 by unfold slope; positivity)] at h3
  have eq' := congrArg (fun z => z*b^4) quartic
  simp only [abs_le,slope] at h1 h2 h3 eq' eq ⊢
  constructor <;> linarith only [h1,h2,h3,eq',eq,show 0 ≤ b^6 by positivity]

end YM.Band

#print axioms YM.Band.major4_at
#print axioms YM.Band.major4_derivative
#print axioms YM.Band.sixth_budget
#print axioms YM.Band.uniform_taylor
#print axioms YM.Band.size
#print axioms YM.Band.sixth
