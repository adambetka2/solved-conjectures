module

public import Fusion.Transport.AxisBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ β e ω Ω Θ K l x y R Q a : ℝ} {f g : ℝ → ℝ}

def centralSize (R Q Θ : ℝ) : ℝ := min ((R^2+Q^2)/1000) (1/(1000*(1+Θ)))

theorem central_pos (Q : ℝ) (hr : 0 < R) (ht : 0 ≤ Θ) : 0 < centralSize R Q Θ := by
  unfold centralSize
  positivity

theorem central_rate (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hs : x^2+y^2 ≤ centralSize S.R S.Q Θ) :
    99/100 ≤ alongRate k θ x y ∧ |change k θ x y| ≤ 1/100 := by
  have hh := ha.2.2.1
  have hp := hh.trans ht
  have hc := (le_min_iff.mp hs).1
  have hu := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hs).2
  have hn : 0 ≤ x^2+y^2 := by positivity
  have h₁ : k^2*(x^2+y^2) ≤ 1/1000 := by
    have hh' := size_small ha
    unfold Cell.diameterSq at hh'
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg k),hh']
  have h₂ : θ*(x^2+y^2) ≤ 1/1000 := by
    linarith only [hu,mul_le_mul_of_nonneg_right ht hn,hn]
  have h₃ : 998/1000 ≤ heightSq k x y := by
    unfold heightSq
    linarith only [h₁,show 0 ≤ k^2*(x-y)^2 by positivity]
  have h₄ : heightSq k x y ≤ 1 := sub_le_self _ (by positivity)
  have he : 0 < heightSq k x y := by linarith only [h₃]
  have hm := norm_nonnegative he
  have hv : 0 < 1+θ*Geometry.normSq k x y := by positivity
  have hg : 0 < strength k θ x y := one_div_pos.mpr hv
  have h₅ : 1+θ*Geometry.normSq k x y ≤ 1001/1000 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left (norm_range k x y).2 hh]
  have h₆ : strength k θ x y ≤ 1 :=
    (div_le_one hv).mpr (le_add_of_nonneg_right (by positivity))
  constructor
  · have h₇ : 998/1000 ≤ strength k θ x y := (le_div_iff₀ hv).mpr (by linarith only [h₅])
    exact (by norm_num : (99:ℝ)/100 ≤ 998/1000*(998/1000)).trans
      (mul_le_mul h₃ h₇ (by norm_num) he.le)
  · have hd : |x^2-y^2| ≤ x^2+y^2 :=
      abs_le.mpr ⟨by linarith only [sq_nonneg x],by linarith only [sq_nonneg y]⟩
    have hr : strength k θ x y ^ 2 * heightSq k x y ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left he.le h₆).trans h₄)
    have h₇ := (mul_le_of_le_one_right (mul_nonneg (sq_nonneg k) (abs_nonneg (x^2-y^2))) h₆).trans
      ((mul_le_mul_of_nonneg_left hd (sq_nonneg k)).trans h₁)
    have h₈ := (mul_le_of_le_one_right (mul_nonneg hh (abs_nonneg (x^2-y^2))) hr).trans
      ((mul_le_mul_of_nonneg_left hd hh).trans h₂)
    unfold change
    dsimp only
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul,abs_neg,abs_pow,sq_abs,abs_of_pos hg,abs_of_nonneg hh,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [h₇,h₈]

theorem central_error (ha : admissible S k θ) (h : inBox S x y)
    (he : |e| = 1) (ho : |ω| ≤ 1/100) (hc : k^2*S.a^2 ≤ 1/100) :
    |e*ω*gain k θ x y*y-S.a^2*k^2*(x+y)| ≤ (|x|+|y|)/50 := by
  obtain ⟨hr,hs,ht,_⟩ := h.regular ha le_rfl
  have hv := ((gain_floor_pos _ _ ha.2.2.1).le.trans hr).trans hs
  have h₁ := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) ht).trans ho) (abs_nonneg y)
  have h₂ := mul_le_mul hc (abs_add_le x y) (abs_nonneg _) (by norm_num)
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_pow,sq_abs,he,one_mul,abs_of_nonneg hv]
  linarith only [h₁,h₂,abs_nonneg x]

end Island

end Fusion.Transport
