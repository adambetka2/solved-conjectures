module

public import Fusion.Transport.AxisFlag

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

open Gate CellTest

variable {S : Cell} {ρ θ Θ σ x y t : ℝ}

theorem angle_span (S : Cell) : S.a*S.N ≤ S.R := by
  have he := angle_small S.layer S.R
  rw [abs_of_pos S.span, ← Cell.N, abs_of_pos S.N_pos, le_div_iff₀ S.layer] at he
  rwa [mul_comm]

theorem cut_span (S : Cell) (hcut : ρ = S.a*S.Q*S.N/4) : 0 < ρ ∧ ρ ≤ S.R*S.Q := by
  have ha := S.layer
  have hq := S.depth
  have hn := S.N_pos
  rw [hcut]
  constructor
  · positivity
  · linarith only [mul_le_mul_of_nonneg_right (angle_span S) hq.le,
      show 0 ≤ S.a*S.Q*S.N by positivity]

theorem length_floor (S : Cell) (hθ : 0 ≤ θ) (hcut : ρ = S.a*S.Q*S.N/4)
    (ht : 0 < |t|) (hu : |t| ≤ 2*ρ) (hr : |t| ≤ S.R*S.Q) :
    S.N/2 ≤ resistance θ S.R S.Q t := by
  have hq := S.depth
  have ha := S.layer
  have hp := div_pos ht hq
  have he := angle_drop ha hp ((div_le_iff₀ hq).mpr hr)
  have hl := angle_small ha (|t|/S.Q)
  rw [abs_of_pos hp, abs_of_pos (angle_pos ha hp)] at hl
  have hj : |t|/S.Q/S.a ≤ S.N/2 := by
    rw [div_le_iff₀ ha, div_le_iff₀ hq]
    linarith only [hu,hcut]
  rw [← Cell.N, div_div_eq_mul_div, log_div (mul_pos S.span hq).ne' ht.ne', log_abs] at he
  have hm : 0 ≤ 1 - t^2/(S.R*S.Q)^2 :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos (mul_pos S.span hq))).mpr
      (sq_le_sq.mpr (hr.trans (le_abs_self _))))
  rw [resistance]
  linarith only [he,hl,hj,
    show 0 ≤ θ*(S.R^2+S.Q^2)*(1 - t^2/(S.R*S.Q)^2) by positivity]

theorem cross_ceiling (S : Cell) (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hx : S.a ≤ |x|)
    (hy : |y| ≤ S.Q) :
    crossing θ S.R y x ≤ S.N - |angle S.a x| + 2 + Θ*S.diameterSq/2 := by
  have hs := log_drop S.layer S.span hx
  rw [← Cell.N,angle_abs S.layer,log_abs] at hs
  have he : θ*(1-x^2/S.R^2)*(y^2+S.R^2) ≤ Θ*S.diameterSq := by
    calc
      _ ≤ θ*1*(y^2+S.R^2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hθ) (by positivity)
      _ ≤ Θ*S.diameterSq := by
        rw [mul_one,Cell.diameterSq,add_comm]
        exact mul_le_mul ht (add_le_add_right
          (sq_le_sq.mpr (hy.trans (le_abs_self _))) _) (by positivity) (hθ.trans ht)
  rw [crossing]
  linarith only [hs,he]

theorem quiet_shortfall (S : Cell) (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hn : 2 ≤ S.N)
    (hcut : ρ = S.a*S.Q*S.N/4) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q)
    (hl : |x*y| ≤ 2*ρ) (σ : ℝ) :
    flag σ x - extendedShare θ S.R S.Q σ x y ≤
      2 * loss S x + (4 + Θ*S.diameterSq)/S.N := by
  have hh := hθ.trans ht
  have hm := S.N_pos
  have he := (extended_range (S := S) hθ σ hx hy).1
  have hf := (flag_range σ x).2
  have hg := loss_nonneg hx
  have hd : 0 ≤ (4+Θ*S.diameterSq)/S.N := by unfold Cell.diameterSq; positivity
  rcases le_total |x| S.a with hs | hs
  · have hsmall := loss_large (hs.trans (show S.a ≤ S.a*S.N/2 by nlinarith [S.layer]))
    linarith
  have hx' := abs_pos.mp (S.layer.trans_le hs)
  by_cases hb : σ = 0 ∨ 0 < σ*x
  · rw [flag,ite_eq_left hb]
    by_cases hz : y = 0
    · rw [extendedShare,ite_eq_left ⟨hz,hx',hb⟩]
      linarith
    have hu := abs_pos.mpr (mul_ne_zero hx' hz)
    have hq := length_floor S hθ hcut hu hl (label_span hx hy)
    have hv : |x*y| < S.R*S.Q := by
      have ha := mul_le_mul_of_nonneg_right (angle_span S) S.depth.le
      linarith only [hl,hcut,ha,mul_pos S.span S.depth]
    have hp := resistance_pos hθ hu hv
    have hsplit := resistance_split θ S.span S.depth hx' hz
    have hw := cross_ceiling S hθ ht hs hy
    have hcomp := crossing_nonneg hθ S.span hx hx' y
    rw [extendedShare,ite_eq_right (by simp [hz]),share,ite_eq_left ⟨hu,hv,hb⟩]
    have hmore : 1 - crossing θ S.Q x y / resistance θ S.R S.Q (x*y) =
        crossing θ S.R y x / resistance θ S.R S.Q (x*y) := by
      rw [eq_div_iff hp.ne',sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
      rw [hsplit,add_sub_cancel_left]
    rw [hmore]
    refine (div_le_div_of_nonneg_left hcomp (half_pos hm) hq).trans ?_
    have hj := (loss_bounds hx).1
    rw [j,abs_div,abs_of_pos hm] at hj
    field_simp at hj ⊢
    linarith only [hw,hj]
  · rw [flag,ite_eq_right hb]
    linarith

end Axis

end Fusion.Transport
