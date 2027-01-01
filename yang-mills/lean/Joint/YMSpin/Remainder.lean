import Band

noncomputable section
set_option autoImplicit false
open Finset Filter Topology
namespace YM.Band
open Improved

def major (x : ℝ) :=
  eps x/32+3*(x/12+eps x)*(9*x/4+eps x)/(1-3*q x)

theorem endpoints :
    major (1/100) ≤ 94626/10^9 ∧ major (-1/100) ≤ 42539/10^9 := by
  constructor
  · have he := Real.sq_sqrt (show 0 ≤ disc (1/100) by norm_num [disc])
    have hn := Real.sqrt_nonneg (disc (1/100))
    have hl : 97302506533/10^11 ≤ Real.sqrt (disc (1/100)) := by
      apply le_of_sq_le_sq _ hn
      rw [he]; norm_num [disc]
    have hd : 0 < 1-3*q (1/100) := by unfold q eps; linarith
    unfold major
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    unfold q eps
    norm_num [disc] at he hl ⊢
    linarith only [he,hl]
  · have he := Real.sq_sqrt (show 0 ≤ disc (-1/100) by norm_num [disc])
    have hn := Real.sqrt_nonneg (disc (-1/100))
    have hl : 102637441727/10^11 ≤ Real.sqrt (disc (-1/100)) := by
      apply le_of_sq_le_sq _ hn
      rw [he]; norm_num [disc]
    have hd : 0 < 1-3*q (-1/100) := by unfold q eps; linarith
    unfold major
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    unfold q eps
    norm_num [disc] at he hl ⊢
    linarith only [he,hl]

def residualMajor (x : ℝ) := (major x+major (-x))/2-21/32*x^2

theorem quota : residualMajor (1/100) ≤ 296*(1/100:ℝ)^4 := by
  unfold residualMajor
  rw [← neg_div]
  linarith only [endpoints.1,endpoints.2]

theorem scale {x R B : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) (a : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ a i) (n : ℕ)
    (h : ∑ i ∈ range n, a i*R^i ≤ B) :
    ∑ i ∈ range n, a i*x^(i+4) ≤ B*x^4 := by
  simp_rw [pow_add,← mul_assoc]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hR i) (hp i)).trans h) (by positivity)

theorem limit {x t : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1/100)
    (a : ℕ → ℝ) (hp : ∀ i, 0 ≤ a i)
    (majorant : ∀ n, (∑ i ∈ range n, a i*(1/100)^i)*(1/100:ℝ)^4 ≤ residualMajor (1/100))
    (p : ℕ → ℝ) (ht : Tendsto p atTop (𝓝 t))
    (approx : ∀ n, |p n| ≤ ∑ i ∈ range n, a i*x^(i+4)) :
    |t| ≤ 296*x^4 := by
  apply le_of_tendsto ht.abs
  apply Eventually.of_forall
  intro n
  exact (approx n).trans (scale hx hr a hp n
    (le_of_mul_le_mul_right ((majorant n).trans quota) (by norm_num)))

theorem lower {b z : ℝ}
    (mode : 1-z/6 ≤ b^2*(71/1260)+296*b^4) :
    6-71/210*b^2-1776*b^4 ≤ z := by
  linarith only [mode]

theorem upper {b z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 6)
    (mode : |1-z/6-b^2*uniform z| ≤ 296*b^4) :
    z ≤ 6-71/210*b^2+1777*b^4 := by
  have hh := (abs_le.mp mode).1
  have h := mul_le_mul_of_nonneg_left (norm_bound hl hu).2 (sq_nonneg b)
  by_cases hc : 6-z ≤ 71/210*b^2
  · linarith only [h,hh,mul_le_mul_of_nonneg_left hc (sq_nonneg b),show 0 ≤ b^4 by positivity]
  · linarith only [hc,show 0 ≤ b^4 by positivity]

end YM.Band

#print axioms YM.Band.endpoints
#print axioms YM.Band.quota
#print axioms YM.Band.scale
#print axioms YM.Band.limit
#print axioms YM.Band.lower
#print axioms YM.Band.upper
