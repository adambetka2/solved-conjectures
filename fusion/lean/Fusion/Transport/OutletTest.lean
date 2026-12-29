module

public import Fusion.Transport.MomentOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate Filter Topology

variable {S : Cell} {n : ℕ} {k θ Q ρ x y : ℝ} {f g : ℝ → ℝ} {v : Flow S}

def slip (k θ : ℝ) (v : Flow S) (u : Test) (z : Rect S) : ℝ :=
  parallel k θ u z.1 z.2 + advection v u z

def gapSq (Q y : ℝ) : ℝ := Q^2-y^2

def facePower (n : ℕ) (Q ρ x : ℝ) : ℝ :=
  power n x * Gate.step (2*Q*x/ρ)

def rightTest (n : ℕ) (Q ρ : ℝ) : Test :=
  tensor (facePower n Q ρ) (gapSq Q)

def wallTest (n : ℕ) (R : ℝ) : Test := tensor (gapSq R) (power n)

theorem gap_smooth (Q : ℝ) : ContDiff ℝ 2 (gapSq Q) := contDiff_const.sub (contDiff_id.pow _)

theorem gap_first (Q x : ℝ) : deriv (gapSq Q) x = -2*x := by
  refine (((hasDerivAt_id' x).pow 2).const_sub (Q^2)).deriv.trans ?_
  norm_num

theorem gap_second (Q x : ℝ) : deriv (deriv (gapSq Q)) x = -2 := by
  rw [funext (gap_first Q)]
  simp

theorem face_power_smooth (n : ℕ) (Q ρ : ℝ) : ContDiff ℝ 2 (facePower n Q ρ) :=
  (power_smooth n).mul (step_smooth.comp ((contDiff_const.mul contDiff_id).div_const _))

theorem right_smooth (n : ℕ) (Q ρ : ℝ) : ContDiff ℝ 2 (rightTest n Q ρ) :=
  tensor_smooth (face_power_smooth n Q ρ) (gap_smooth Q)

theorem wall_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ 2 (wallTest n R) :=
  tensor_smooth (gap_smooth R) (power_smooth n)

theorem face_power_full (n : ℕ) (hρ : 0 < ρ) (hx : ρ ≤ x*Q) :
    facePower n Q ρ =ᶠ[𝓝 x] power n := by
  have ht : 1 < 2*Q*x/ρ := (lt_div_iff₀ hρ).mpr (by linarith only [hx,hρ])
  have hc : Continuous (fun t => 2*Q*t/ρ) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with t h
  simp [facePower,step_one (le_of_lt (show 1 < 2*Q*t/ρ from h))]

theorem face_power_off (n : ℕ) (hQ : 0 < Q) (hρ : 0 < ρ) (hx : x < 0) :
    facePower n Q ρ =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [gt_mem_nhds hx] with t ht
  have he := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*Q) (le_of_lt (show t < 0 from ht))) hρ.le
  simp [facePower,step_zero he]

theorem tensor_slip (k θ : ℝ) (v : Flow S) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Rect S) :
    slip k θ v (tensor f g) z = operate k θ 0 f g z.1 z.2 +
      ((v z).1*deriv f z.1*g z.2+(v z).2*f z.1*deriv g z.2) := by
  rw [slip,tensor_advection v hf hg]
  congr 1
  have he := generator_tensor k θ hf hg z
  have hd (i : ℝ) : diagonal z.1 z.2 i (tensor f g) = along z 1 i (tensor f g) := by
    funext t
    rw [diagonal,along,mul_one,mul_comm i t]
  simp only [generator,perpendicular,hd,tensor_second hf hg,tensor_deriv hf hg,
    zero_mul,add_zero,operate,heightSq] at he ⊢
  linarith only [he]

def outletRate (n : ℕ) (Q b c x y p q : ℝ) : ℝ :=
  exponent n*gapSq Q y*((exponent n*b+c)*power n x+x*p*(x^2)^n) +
  2*power n x*((2*(exponent n-1)*b+c)*y^2-y*q)

theorem right_rate (v : Flow S) (n : ℕ) (k θ : ℝ) (hρ : 0 < ρ) (z : Rect S)
    (hx : ρ ≤ z.1.val*S.Q) :
    slip k θ v (rightTest n S.Q ρ) z =
      outletRate n S.Q (heightSq k z.1 z.2*strength k θ z.1 z.2) (change k θ z.1 z.2)
        z.1 z.2 (v z).1 (v z).2 := by
  have he := face_power_full n hρ hx
  rw [rightTest,tensor_slip k θ v (face_power_smooth _ _ _) (gap_smooth _)]
  simp only [operate,he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds,gap_second,gap_first,
    power_second,power_first,outletRate,power_step]
  ring

theorem right_off (v : Flow S) (n : ℕ) (k θ : ℝ) (hρ : 0 < ρ) (z : Rect S)
    (hx : z.1.val < 0) : slip k θ v (rightTest n S.Q ρ) z = 0 := by
  have he := face_power_off n S.depth hρ hx
  rw [rightTest,tensor_slip k θ v (face_power_smooth _ _ _) (gap_smooth _)]
  simp [operate,he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds]

theorem wall_rate (v : Flow S) (n : ℕ) (k θ : ℝ) (z : Rect S) :
    slip k θ v (wallTest n S.R) z =
      outletRate n S.R (heightSq k z.1 z.2*strength k θ z.1 z.2) (-change k θ z.1 z.2)
        z.2 z.1 (v z).2 (v z).1 := by
  rw [wallTest,tensor_slip k θ v (gap_smooth _) (power_smooth _)]
  simp only [operate,gap_second,gap_first,power_second,power_first,outletRate,power_step]
  ring

end Island

end Fusion.Transport
