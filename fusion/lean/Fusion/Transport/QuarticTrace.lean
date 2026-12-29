module

public import Fusion.Transport.DriftBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell}

def pad (R x : ℝ) : ℝ := R^4-x^4

def inset (S : Cell) : Test := tensor (pad S.R) (pad S.Q)

def lengthLoss (R Q k θ x y : ℝ) : ℝ :=
  16*heightSq k x y*strength k θ x y*(x^4*Q^4+y^4*R^4) +
    4*change k θ x y*(x^4*Q^4-y^4*R^4)

def sideLoss (R Q k x y : ℝ) : ℝ :=
  12*(1-k^2*(x+y)^2/2)*(x^2*pad Q y+y^2*pad R x) +
    16*k^2*(x+y)^2*x^3*y^3 - 4*k^2*(x+y)*(x^3*pad Q y+y^3*pad R x)

def driftLoss (R Q x y p q : ℝ) : ℝ :=
  4*(x^3*pad Q y*p+y^3*pad R x*q)

theorem pad_smooth (R : ℝ) : ContDiff ℝ 2 (pad R) :=
  contDiff_const.sub (contDiff_id.pow 4)

theorem inset_smooth (S : Cell) : ContDiff ℝ 2 (inset S) :=
  tensor_smooth (pad_smooth _) (pad_smooth _)

theorem pad_range {x R : ℝ} (hx : |x| ≤ R) : 0 ≤ pad R x ∧ pad R x ≤ R^4 := by
  have he := pow_le_pow_left₀ (abs_nonneg x) hx 4
  rw [Even.pow_abs (by decide : Even 4)] at he
  exact ⟨sub_nonneg.mpr he,sub_le_self _ (by positivity)⟩

theorem pad_first (R x : ℝ) : deriv (pad R) x = -4*x^3 := by
  refine (((hasDerivAt_id' x).pow 4).const_sub (R^4)).deriv.trans ?_
  norm_num

theorem pad_second (R x : ℝ) : deriv (deriv (pad R)) x = -12*x^2 := by
  rw [funext (pad_first R)]
  refine (((hasDerivAt_id' x).pow 3).const_mul (-4)).deriv.trans ?_
  norm_num
  ring

theorem inset_run (k θ : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (inset S) z =
      -(lengthLoss S.R S.Q k θ z.1 z.2 + S.a^2*sideLoss S.R S.Q k z.1 z.2 +
        driftLoss S.R S.Q z.1 z.2 (v z).1 (v z).2) := by
  rw [moving,inset,generator_tensor k θ (pad_smooth _) (pad_smooth _),
    tensor_advection v (pad_smooth _) (pad_smooth _)]
  simp only [operate,pad_second,pad_first,lengthLoss,sideLoss,driftLoss]
  unfold pad
  ring

theorem inset_out (F : Flux S) : F.output (inset S) = 0 := by
  simp [Flux.output,inset,tensor,pad,trace,Even.neg_pow (by decide : Even 4)]

end Island

end Fusion.Transport
