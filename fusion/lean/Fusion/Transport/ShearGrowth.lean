module

public import Fusion.Transport.OutletTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate

def slipCost (ν R Q ρ : ℝ) : ℝ := ν*(R^2+Q^2)^2/ρ^2

def dominates (n : ℕ) (R Q Θ ν ρ : ℝ) : Prop :=
  6 + 4*ν + slipCost ν R Q ρ ≤ exponent n*(1/(2*(1+Θ*(R^2+Q^2))))

variable {S : Cell} {n : ℕ} {R Q k θ Θ ν ρ x y p q b c L : ℝ} {v : Flow S}

theorem dominates_exists (R Q ν ρ : ℝ) (ht : 0 ≤ Θ) : ∃ n, dominates n R Q Θ ν ρ := by
  have he : 0 < 1/(2*(1+Θ*(R^2+Q^2))) := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((6 + 4*ν + slipCost ν R Q ρ)/(1/(2*(1+Θ*(R^2+Q^2)))))
  exact ⟨n,(div_le_iff₀ he).mp (hn.le.trans (by unfold exponent; linarith))⟩

theorem moment_dominates (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hn : dominates n S.R S.Q Θ ν ρ) (z : Rect S) :
    moment n (z.1,z.2) ≤ moving k θ v (moment n) z := by
  have hp := hv.1
  exact moment_growth ha ht hv ((le_add_of_nonneg_right
    (by unfold slipCost; positivity : 0 ≤ slipCost ν S.R S.Q ρ)).trans hn) z

theorem slip_pair (hn : 0 ≤ ν) (hv : p^2+q^2 ≤ ν^2*(x^2+y^2)) (hρ : 0 < ρ)
    (he : ρ ≤ x*y) (hs : x^2+y^2 ≤ R^2+Q^2) :
    |x*p| ≤ slipCost ν R Q ρ*x^2 := by
  have hp : |x*p| ≤ ν*(x^2+y^2) := by
    simpa using flow_pair (x := x) (y := y) (p := p) (q := 0) hn
      (by linarith only [hv,sq_nonneg q])
  refine hp.trans ((mul_le_mul_of_nonneg_left hs hn).trans ?_)
  have hr : ρ^2 ≤ (R^2+Q^2)*x^2 := by
    have hh := pow_le_pow_left₀ hρ.le he 2
    linarith only [hh,mul_le_mul_of_nonneg_right hs (sq_nonneg x),sq_nonneg (x^2)]
  rw [slipCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ ν*(R^2+Q^2))]

theorem outlet_rate_nonneg (hb : 0 ≤ b) (hc : |c| ≤ 5) (hn : 6 + L ≤ exponent n*b)
    (hy : |y| ≤ Q) (hp : |x*p| ≤ L*x^2) (hq : |y*q| ≤ L*y^2) :
    0 ≤ outletRate n Q b c x y p q := by
  have he := exponent_two n
  have h₁ : L ≤ exponent n*b+c := by linarith only [hn,(abs_le.mp hc).1]
  have h₂ : L ≤ 2*(exponent n-1)*b+c := by
    linarith only [h₁,mul_le_mul_of_nonneg_right he hb]
  have hp' : 0 ≤ (exponent n*b+c)*power n x+x*p*(x^2)^n := by
    rw [power_step]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hp).1
      (by positivity : 0 ≤ (x^2)^n),mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ (x^2)^n*x^2)]
  have hq' : 0 ≤ (2*(exponent n-1)*b+c)*y^2-y*q := sub_nonneg.mpr
    ((abs_le.mp hq).2.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
  exact add_nonneg (mul_nonneg (mul_nonneg (by linarith only [he])
    (sub_nonneg.mpr (sq_le_sq.mpr (hy.trans (le_abs_self _))))) hp')
    (mul_nonneg (mul_nonneg (by norm_num) (power_nonneg n x)) hq')

theorem outlet_growth (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hρ : 0 < ρ) (hn : dominates n S.R S.Q Θ ν ρ) (z : Rect S)
    (he : ρ ≤ z.1.val*z.2.val) :
    0 ≤ slip k θ v (rightTest n S.Q ρ) z ∧ 0 ≤ slip k θ v (wallTest n S.R) z := by
  obtain ⟨hb,hc⟩ := shear_rate ha ht z
  have hΘ := ha.2.2.1.trans ht
  have hp := hv.1
  have h₁ := abs_le.mpr z.1.property
  have h₂ := abs_le.mpr z.2.property
  have ht' := radius_span h₁ h₂
  have hs := slip_pair hp (hv.2 z) hρ he ht'
  have hg := slip_pair (x := z.2) (y := z.1) (p := (v z).2) (q := (v z).1)
    (R := S.R) (Q := S.Q) hp (by rw [add_comm,add_comm (z.2.val^2)]; exact hv.2 z)
    hρ (by rw [mul_comm]; exact he) (by rw [add_comm]; exact ht')
  have hl : 6 + slipCost ν S.R S.Q ρ ≤ exponent n*(heightSq k z.1 z.2*strength k θ z.1 z.2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith only [exponent_two n]))
    unfold dominates at hn
    linarith only [hn,hp]
  have hr := le_trans (by positivity : 0 ≤ 1/(2*(1+Θ*(S.R^2+S.Q^2)))) hb
  constructor
  · rcases lt_or_ge z.1.val 0 with hx|hx
    · exact (right_off v n k θ hρ z hx).symm.le
    rw [right_rate v n k θ hρ z (he.trans (mul_le_mul_of_nonneg_left z.2.property.2 hx))]
    exact outlet_rate_nonneg hr hc hl h₂ hs hg
  rw [wall_rate]
  exact outlet_rate_nonneg hr (by rw [abs_neg]; exact hc) hl h₁ hg hs

end Island

end Fusion.Transport
