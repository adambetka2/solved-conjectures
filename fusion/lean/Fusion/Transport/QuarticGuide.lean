module

public import Fusion.Transport.QuarticTrace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ : ℝ}

private theorem guide_factor {K s d H r M : ℝ} (ht : 0 ≤ θ)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hd : |d| ≤ s) (hc : K*s ≤ 1/4) (hh : 0 ≤ H)
    (hu : H ≤ 1) (hm : H*s ≤ M) (hr : r = 1/(1+θ*M)) (hp : 0 ≤ r) (hw : r ≤ 1) :
    16*H*r + 4*|(-K)*d*r - 2*θ*r^2*H^2*d| ≤ 17 := by
  have he : r - r^2 = θ*r^2*M := by
    have hm' := (mul_nonneg hh hs).trans hm
    rw [hr]
    field_simp
    ring
  have h₁ : H^2*s ≤ M :=
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one hh hu (by decide : (2:ℕ) ≠ 0)) hs).trans hm
  have h₂ : (-K)*d*r - 2*θ*r^2*H^2*d = -(K*r+2*θ*r^2*H^2)*d := by ring
  rw [h₂,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ K*r+2*θ*r^2*H^2)]
  have h₃ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ K*r+2*θ*r^2*H^2)
  linarith only [h₃,he,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ θ*r^2),
    mul_le_mul_of_nonneg_right hc hp,mul_le_mul_of_nonneg_right hu hp,hw,sq_nonneg (r-1)]

theorem change_cap (ha : admissible S k θ) (z : Rect S) :
    16*heightSq k z.1 z.2*strength k θ z.1 z.2+4*|change k θ z.1 z.2| ≤ 17 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hh,hp,_,hw⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  exact guide_factor ha.2.2.1 (sq_nonneg _) (by positivity)
    (abs_le.mpr ⟨by linarith [sq_nonneg z.1.val],by linarith [sq_nonneg z.2.val]⟩)
    (curvature_radius ha z) hh.le (height_range ha.1.le ha.2.1 hx hy).2
    (norm_range k z.1 z.2).1 rfl (one_div_pos.mpr hp).le hw

theorem quartic_cap {x R Q J : ℝ} (hx : |x| ≤ R) (hq : Q^2 ≤ J) :
    x^2*Q^4 ≤ R^2*Q^2*J := by
  have he := sq_le_sq.mpr (hx.trans (le_abs_self _))
  calc
    _ = x^2*Q^2*Q^2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg Q)) hq
      (sq_nonneg _) (by positivity)

theorem length_cap (ha : admissible S k θ) (z : Rect S) :
    lengthLoss S.R S.Q k θ z.1 z.2 ≤
      17*S.R^2*S.Q^2*max (S.R^2) (S.Q^2)*(z.1.val^2+z.2.val^2) := by
  let J := max (S.R^2) (S.Q^2)
  let x := z.1.val
  let y := z.2.val
  let X := x^4*S.Q^4
  let Y := y^4*S.R^4
  have hx : x^2*S.Q^4 ≤ S.R^2*S.Q^2*J :=
    quartic_cap (abs_le.mpr z.1.property) (le_max_right _ _)
  have hy : y^2*S.R^4 ≤ S.Q^2*S.R^2*J :=
    quartic_cap (abs_le.mpr z.2.property) (le_max_left _ _)
  have he : X+Y ≤ S.R^2*S.Q^2*J*(x^2+y^2) := by
    unfold X Y
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg x),
      mul_le_mul_of_nonneg_left hy (sq_nonneg y)]
  have hp : 0 ≤ X := by unfold X; positivity
  have hq : 0 ≤ Y := by unfold Y; positivity
  have hd : |X-Y| ≤ X+Y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ := (le_abs_self (change k θ x y*(X-Y))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hd (abs_nonneg _)))
  have ht : 16*heightSq k x y*strength k θ x y+4*|change k θ x y| ≤ 17 :=
    change_cap ha z
  change 16*heightSq k x y*strength k θ x y*(X+Y)+4*change k θ x y*(X-Y) ≤
    17*S.R^2*S.Q^2*J*(x^2+y^2)
  linarith only [hδ,he,mul_le_mul_of_nonneg_right ht (add_nonneg hp hq)]

end Island

end Fusion.Transport
