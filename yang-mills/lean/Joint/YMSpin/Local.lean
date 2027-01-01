import Range

noncomputable section
set_option autoImplicit false
namespace YM.Local
open Improved

def weight (s : ℝ) := 1/((1-s)^2*(1-5*s))

theorem endpoint : q (1/100) ≤ 27/1000 ∧ q (-1/100) ≤ -263/10000 := by
  constructor
  · have he := Real.sq_sqrt (show 0 ≤ disc (1/100) by norm_num [disc])
    have hl : 973/1000 ≤ Real.sqrt (disc (1/100)) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [he]; norm_num [disc]
    unfold q eps
    linarith
  · have he := Real.sq_sqrt (show 0 ≤ disc (-1/100) by norm_num [disc])
    have hl : 10263/10000 ≤ Real.sqrt (disc (-1/100)) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [he]; norm_num [disc]
    unfold q eps
    linarith

theorem mono {s t : ℝ} (hst : s ≤ t) (ht : t < 1/5) : weight s ≤ weight t := by
  have ha : 0 < 1-5*t := by linarith
  have hb : 0 < 1-t := by linarith
  have hc : 0 < 1-5*s := by linarith
  have hd : 0 < 1-s := by linarith
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  exact mul_le_mul (pow_le_pow_left₀ hb.le (by linarith) 2) (by linarith)
    ha.le (sq_nonneg _)

theorem gram :
    32*((weight (q (1/100))+weight (q (-1/100)))/2-1) < 1 := by
  have ha := mono endpoint.1 (by norm_num)
  have hb := mono endpoint.2 (by norm_num)
  have hc : 32*((weight (27/1000)+weight (-263/10000))/2-1) < 1 := by
    norm_num [weight]
  linarith only [ha,hb,hc]

theorem contour {d : ℝ} (hd : 9 ≤ d) :
    0 < d-36/5 ∧ d/(d-36/5) ≤ 5 ∧ 1/(d-36/5) ≤ 5/6 := by
  have hp : 0 < d-36/5 := by linarith
  exact ⟨hp,(div_le_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

theorem derivative :
    (1/100/12+1/3000:ℝ)*(9/400+1/3000)/(1-3*(27/1000))^2 < 1/1000 ∧
    eps (1/100) ≤ 1/3000 := by
  have h := endpoint.1
  unfold q at h
  exact ⟨by norm_num,by linarith⟩

theorem motion {m z b g r u : ℝ} (hz : m ≤ z)
    (root : 1-m/6 = u) (lip : r-u ≤ (z-m)/1000)
    (mode : 1-z/6 ≤ r-b^2*g/1500) :
    m+b^2*g/255 ≤ z := by
  linarith only [hz,root,lip,mode]

theorem higher {m z b g : ℝ} (hz : 6 ≤ z) (hg : g ≤ 24) (hb : |b| ≤ 1/100)
    (h : m ≤ 6-71/210*b^2+1777*b^4) :
    m+b^2*g/255 ≤ z := by
  have hp : b^2 ≤ (1/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  linarith only [h,hz,mul_le_mul_of_nonneg_right hp (sq_nonneg b),
    mul_le_mul_of_nonneg_left hg (sq_nonneg b),sq_nonneg b]

end YM.Local

#print axioms YM.Local.endpoint
#print axioms YM.Local.mono
#print axioms YM.Local.gram
#print axioms YM.Local.contour
#print axioms YM.Local.derivative
#print axioms YM.Local.motion
#print axioms YM.Local.higher
