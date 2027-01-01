module

public import FiniteGLR.SeparationStatement

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

variable {u : Field} {v : ℝ → ℂ}
open scoped RealInnerProductSpace

def edge (d T : ℝ) (v : ℝ → ℂ) : ℝ :=
  ∫ θ in -π..π, scale (focus d T) T θ * ‖v θ‖ ^ 2

def variance (m : ℂ) (v : ℝ → ℂ) : ℝ := ∫ θ in -π..π, ‖v θ - m‖ ^ 2

theorem weighted_center {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ θ, 0 ≤ w θ)
    (hv : Continuous v) (hz : (∫ θ in -π..π, w θ • v θ) = 0) (m : ℂ) :
    (∫ θ in -π..π, w θ * ‖v θ‖ ^ 2) ≤ ∫ θ in -π..π, w θ * ‖v θ - m‖ ^ 2 := by
  let y := fun θ => 2 * ⟪m,w θ • v θ⟫
  have hc : Continuous y := continuous_const.mul (continuous_const.inner (hw.smul hv))
  have hi : (∫ θ in -π..π, y θ) = 0 := by
    unfold y
    rw [intervalIntegral.integral_const_mul,
      (show (∫ θ in -π..π, ⟪m,w θ • v θ⟫) = ⟪m,(∫ θ in -π..π, w θ • v θ)⟫ from
        (innerSL ℝ m).intervalIntegral_comp_comm ((hw.smul hv).intervalIntegrable _ _)),
      hz, inner_zero_right,mul_zero]
  let x := fun θ => w θ * ‖v θ‖ ^ 2
  have hx : Continuous x := hw.mul (hv.norm.pow 2)
  calc
    _ = ∫ θ in -π..π, x θ - y θ := by
      rw [intervalIntegral.integral_sub (hx.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        hi,sub_zero]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on (neg_le_self pi_pos.le)
        ((hx.sub hc).intervalIntegrable _ _)
        ((hw.mul ((hv.sub continuous_const).norm.pow 2)).intervalIntegrable _ _) ?_
      intro θ _
      dsimp only [x,y]
      rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (v θ)]
      nlinarith [mul_nonneg (hn θ) (sq_nonneg ‖m‖)]

theorem weight_le (hd : 0 < d) (hT : 0 < T) (hc : 2 ≤ cosh T) (θ : ℝ) :
    2 / radius d T * scale (focus d T) T θ ≤ cost 1 T false := by
  have hh : 0 < cosh T - cos θ := denom_pos hT.ne' θ
  have hh' := cosh_pos T
  have hs := sinh_pos_iff.mpr hT
  rw [radius,scale,focus,denom,cost,ite_eq_right (by decide),freeCost,one_mul,tanh_eq_sinh_div_cosh]
  field_simp
  linarith [cos_le_one θ]

theorem edge_variance (hd : 0 < d) (hT : 0 < T) (hc : 2 ≤ cosh T)
    (hv : Continuous v) (hz : zeroTrace d T v) (m : ℂ) :
    2 / radius d T * edge d T v ≤ cost 1 T false * variance m v := by
  have hw := continuous_scale (focus d T) hT.ne'
  have hn (θ) : 0 ≤ scale (focus d T) T θ :=
    (div_pos (focus_pos hd hT) (denom_pos hT.ne' θ)).le
  have hm := weighted_center hw hn hv hz m
  refine le_trans (mul_le_mul_of_nonneg_left hm
    (by have := radius_pos hd T; positivity : 0 ≤ 2 / radius d T)) ?_
  unfold variance
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (cost 1 T false)]
  have he : Continuous (fun θ => ‖v θ - m‖ ^ 2) := (hv.sub continuous_const).norm.pow 2
  refine intervalIntegral.integral_mono_on (neg_le_self pi_pos.le)
    ((continuous_const.mul (hw.mul he)).intervalIntegrable _ _)
    ((continuous_const.mul he).intervalIntegrable _ _)
    ?_
  intro θ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le hd hT hc θ) (sq_nonneg _)

end FiniteGLR.Collar.Bipolar
end
