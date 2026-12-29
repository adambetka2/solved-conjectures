module

public import Fusion.Transport.FluxTests
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace LabelTest

open CellTest Polynomial

variable {S : Cell} {F : Flux S} {K : Coefficients S} {f g : ℝ → ℝ}

def carried (p f g : ℝ → ℝ) : Test :=
  fun z => p (z.1 * z.2) * (f z.1 * g z.2)

def slopeCost (K : Coefficients S) (f g : ℝ → ℝ) (z : Rect S) : ℝ :=
  let x := z.1.val
  let y := z.2.val
  2 * S.a ^ 2 * (y * deriv f x * g y + x * f x * deriv g y) +
    (K.driftX z * y + K.driftY z * x) * (f x * g y)

def curvature (S : Cell) (f g : ℝ → ℝ) (z : Rect S) : ℝ :=
  S.a ^ 2 * (z.1.val ^ 2 + z.2.val ^ 2) * (f z.1 * g z.2)

def mix (K : Coefficients S) (p q r f g : ℝ → ℝ) (z : Rect S) : ℝ :=
  let t := z.1.val * z.2.val
  p t * K.operate f g z + q t * slopeCost K f g z + r t * curvature S f g z

def march (f : ℝ → ℝ) (x : ℝ) : ℝ := x * f x

theorem march_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (march f) := contDiff_id.mul hf

theorem march_jet (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (march f) x = f x + x * deriv f x ∧
    deriv (deriv (march f)) x = 2 * deriv f x + x * deriv (deriv f) x := by
  have hd (t : ℝ) := (hf.differentiable (by decide) t).hasDerivAt
  have he (t : ℝ) : deriv (march f) t = f t + t * deriv f t := by
    exact ((hasDerivAt_id' t).fun_mul (hd t)).deriv.trans (by ring)
  refine ⟨he _, ?_⟩
  rw [funext he]
  have h' := ((deriv_smooth hf).differentiable one_ne_zero x).hasDerivAt
  exact ((hd x).add ((hasDerivAt_id' x).fun_mul h')).deriv.trans (by ring)

theorem march_law (K : Coefficients S) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Rect S) :
    K.operate (march f) (march g) z =
      z.1.val * z.2.val * K.operate f g z + slopeCost K f g z := by
  simp only [Coefficients.operate, projected, (march_jet hf _).1, (march_jet hf _).2,
    (march_jet hg _).1, (march_jet hg _).2, slopeCost]
  unfold march
  ring

theorem march_slope (K : Coefficients S) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Rect S) :
    slopeCost K (march f) (march g) z =
      z.1.val * z.2.val * slopeCost K f g z + 2 * curvature S f g z := by
  simp only [slopeCost, curvature, (march_jet hf _).1, (march_jet hg _).1]
  unfold march
  ring

theorem polynomial (hs : F.steady K) (P : ℝ[X]) :
    ∀ f g : ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    F.Tests (carried (fun t => P.eval t) f g)
      (mix K (fun t => P.eval t) (fun t => P.derivative.eval t)
        (fun t => P.derivative.derivative.eval t) f g) := by
  induction P using Polynomial.induction_on with
  | C a =>
      intro f g hf hg
      have h := (Flux.Tests.multiply hs hf hg).scale a
      convert h using 1
      · ext z
        simp [carried, tensor]
      · ext z
        simp [mix]
  | add P Q hp hq =>
      intro f g hf hg
      have h := (hp f g hf hg).add (hq f g hf hg)
      convert h using 1
      · ext z
        simp only [carried, eval_add, Pi.add_apply]
        ring
      · ext z
        simp only [mix, map_add, eval_add, Pi.add_apply]
        ring
  | monomial n a h =>
      intro f g hf hg
      have ht := h _ _ (march_smooth hf) (march_smooth hg)
      rw [pow_succ, ← mul_assoc]
      convert ht using 1
      · ext z
        simp only [carried, march, eval_mul, eval_X]
        ring
      · ext z
        simp only [mix, derivative_mul, derivative_X, map_add, derivative_one, eval_add, eval_mul,
          eval_X, eval_one, eval_zero, march_law K hf hg, march_slope K hf hg]
        unfold curvature march
        ring

end LabelTest

end Fusion.Transport
