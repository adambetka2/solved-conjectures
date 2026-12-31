import Stencil

noncomputable section
set_option autoImplicit false
namespace YM.Band
open Improved

theorem double_endpoints :
    major (1/50) ≤ 5268592/10^10 ∧ major (-1/50) ≤ 955540/10^10 := by
  constructor
  · have he := Real.sq_sqrt (show 0 ≤ disc (1/50) by norm_num [disc])
    have hn := Real.sqrt_nonneg (disc (1/50))
    have hl : 94539821121989/10^14 ≤ Real.sqrt (disc (1/50)) := by
      apply le_of_sq_le_sq _ hn
      rw [he]; norm_num [disc]
    have hd : 0 < 1-3*q (1/50) := by unfold q eps; linarith
    unfold major
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    unfold q eps
    norm_num [disc] at he hl ⊢
    linarith only [he,hl]
  · have he := Real.sq_sqrt (show 0 ≤ disc (-1/50) by norm_num [disc])
    have hn := Real.sqrt_nonneg (disc (-1/50))
    have hl : 105219347608/10^11 ≤ Real.sqrt (disc (-1/50)) := by
      apply le_of_sq_le_sq _ hn
      rw [he]; norm_num [disc]
    have hd : 0 < 1-3*q (-1/50) := by unfold q eps; linarith
    unfold major
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    unfold q eps
    norm_num [disc] at he hl ⊢
    linarith only [he,hl]

theorem double_tail :
    residualMajor (1/50)-major4 0*(1/50)^4 ≤ 29000*(1/50:ℝ)^6 := by
  rw [major4_at]
  unfold residualMajor
  rw [← neg_div]
  linarith only [double_endpoints.1,double_endpoints.2]

theorem weighted (n : ℕ) :
    ((n:ℝ)+6)^2*(1/2)^n ≤ 36 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (1/2:ℝ) n]
    have h : ((n:ℝ)+1+6)^2/2 ≤ ((n:ℝ)+6)^2 := by
      nlinarith [show (0:ℝ) ≤ n by positivity]
    linarith only [ih,mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (1/2)^n by positivity)]

theorem fourth_bound {f s : ℝ} (h : f ≤ 41/100/6+1/12*(71/210)+180*s)
    (hs : s ≤ 13/25*(1/100)^2) : f ≤ 11/100 := by
  linarith

theorem neighbor_bound {z : ℝ} (hl : 59/10 ≤ z) (hu : z ≤ 6) :
    1/300 ≤ off z := by
  have ha : 0 < 9-z := by linarith
  have hb : 0 < 13-z := by linarith
  unfold off
  field_simp
  nlinarith

theorem strong {b a g f : ℝ} (hb : |b| ≤ 1/100) (ha : 1/300 ≤ a) (hg : 0 ≤ g)
    (est : (a*b^2-11/100*b^4-9*29000*b^6)*g ≤ f) :
    1/1500*b^2*g ≤ f := by
  have h : b^2 ≤ (1/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hh : b^4 ≤ (1/100:ℝ)^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h 2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hg) est
  linarith only [mul_nonneg (show 0 ≤ a-11/100*b^2-9*29000*b^4-1/1500 by
    linarith) (sq_nonneg b)]

end YM.Band

#print axioms YM.Band.double_endpoints
#print axioms YM.Band.double_tail
#print axioms YM.Band.weighted
#print axioms YM.Band.fourth_bound
#print axioms YM.Band.neighbor_bound
#print axioms YM.Band.strong
