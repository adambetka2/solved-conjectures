module

public import Fusion.Transport.Shear
public import Fusion.Transport.VoltageDecision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

def exponent (n : ℕ) : ℝ := 2*n+2

def power (n : ℕ) (x : ℝ) : ℝ := (x^2)^(n+1)

def moment (n : ℕ) : Test := fun p => power n p.1 + power n p.2

theorem exponent_two (n : ℕ) : 2 ≤ exponent n := le_add_of_nonneg_left (by positivity)

theorem power_smooth (n : ℕ) : ContDiff ℝ 2 (power n) := (contDiff_id.pow 2).pow _

theorem moment_smooth (n : ℕ) : ContDiff ℝ 2 (moment n) :=
  ((power_smooth n).comp contDiff_fst).add ((power_smooth n).comp contDiff_snd)

theorem power_nonneg (n : ℕ) (x : ℝ) : 0 ≤ power n x := by unfold power; positivity

theorem moment_nonneg (n : ℕ) (p : ℝ × ℝ) : 0 ≤ moment n p :=
  add_nonneg (power_nonneg _ _) (power_nonneg _ _)

theorem power_step (n : ℕ) (x : ℝ) : power n x = (x^2)^n*x^2 := pow_succ _ _

theorem power_first (n : ℕ) (x : ℝ) :
    deriv (power n) x = exponent n*x*(x^2)^n := by
  refine ((((hasDerivAt_id' x).pow 2).pow (n+1)).deriv).trans ?_
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
    Nat.reduceSub,pow_one,exponent]
  ring

theorem power_second (n : ℕ) (x : ℝ) :
    deriv (deriv (power n)) x = exponent n*(exponent n-1)*(x^2)^n := by
  have he : deriv (power n) = fun t => exponent n*t^(2*n+1) := by
    funext t
    rw [power_first,pow_succ t (2*n),pow_mul]
    ring
  rw [he]
  refine (((hasDerivAt_id' x).pow (2*n+1)).const_mul (exponent n)).deriv.trans ?_
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
    pow_mul,exponent]
  ring

theorem moment_cap {R Q x y : ℝ} (n : ℕ) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    moment n (x,y) ≤ moment n (R,Q) :=
  add_le_add (pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr (hx.trans (le_abs_self _))) _)
    (pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr (hy.trans (le_abs_self _))) _)

theorem moment_inf {x y ρ : ℝ} (n : ℕ) (hρ : 0 < ρ) (ht : ρ ≤ x*y) :
    ρ^(n+1) ≤ moment n (x,y) := by
  rcases le_total (x^2) (y^2) with h|h
  · have hy : ρ ≤ y^2 := by linarith only [h,ht,sq_nonneg (x-y)]
    exact le_add_of_nonneg_of_le (power_nonneg _ _) (pow_le_pow_left₀ hρ.le hy _)
  · have hx : ρ ≤ x^2 := by linarith only [h,ht,sq_nonneg (x-y)]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hρ.le hx _) (power_nonneg _ _)

theorem moment_drift {x y p ν : ℝ} (n : ℕ) (hn : 0 ≤ ν)
    (hv : p^2 ≤ ν^2*(x^2+y^2)) :
    |x*p*(x^2)^n| ≤ 2*ν*(power n x+power n y) := by
  have he : |x*p| ≤ ν*(x^2+y^2) := by
    simpa using flow_pair (x := x) (y := y) (p := p) (q := 0) hn (by simpa using hv)
  have ht : (x^2+y^2)*(x^2)^n ≤ 2*(power n x+power n y) := by
    rw [power_step,power_step]
    rcases le_total (x^2) (y^2) with h|h
    · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h n)
        (sq_nonneg y),show 0 ≤ (x^2)^n*x^2 by positivity,show 0 ≤ (y^2)^n*y^2 by positivity]
    · linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (x^2)^n),
        show 0 ≤ (y^2)^n*y^2 by positivity]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (x^2)^n)]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (x^2)^n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht hn]

theorem shear_rate {S : Cell} {k θ Θ : ℝ} (ha : admissible S k θ) (ht : θ ≤ Θ)
    (z : Rect S) :
    (1/(2*(1+Θ*(S.R^2+S.Q^2))) ≤ heightSq k z.1 z.2*strength k θ z.1 z.2) ∧
    |change k θ z.1 z.2| ≤ 5 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hh,hp,hl,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hh' := (height_range ha.1.le ha.2.1 hx hy).1
  have hd := zero_lt_one.trans_le (S.factor_one ha.2.2.1)
  have hr : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hp
  constructor
  · rw [show 1/(2*(1+Θ*(S.R^2+S.Q^2))) = (1/2)*(1/(1+Θ*(S.R^2+S.Q^2))) by simp only [one_div,mul_inv]]
    have he := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ S.R^2+S.Q^2)
    have hu := one_div_le_one_div_of_le hd (show S.factor θ ≤ 1+Θ*(S.R^2+S.Q^2)
      from add_le_add_right he _)
    exact mul_le_mul (by linarith only [hh']) (hu.trans hl)
      ((one_div_pos.mpr (hd.trans_le (add_le_add_right he _))).le) hh.le
  · linarith only [change_cap ha z,mul_pos hh hr]

end Island

end Fusion.Transport
