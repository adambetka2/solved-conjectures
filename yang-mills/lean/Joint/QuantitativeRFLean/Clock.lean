import Tilt

noncomputable section
set_option autoImplicit false
open MeasureTheory Real Finset
namespace QRF.Clock

def density (n : ℕ) (b t : ℝ) := sin t^(2*n)*exp (b*cos t)
def Z (n : ℕ) (b : ℝ) := ∫ t in (0:ℝ)..π, density n b t
def X (n : ℕ) (b : ℝ) := ∫ t in (0:ℝ)..π, density n b t*cos t

theorem ibp_deriv (n : ℕ) (b t : ℝ) :
    HasDerivAt (fun s => sin s^(2*n+1)*exp (b*cos s))
      ((2*(n:ℝ)+1)*(density n b t*cos t)-b*density (n+1) b t) t := by
  have hh := ((hasDerivAt_sin t).pow (2*n+1)).mul
    ((hasDerivAt_cos t).const_mul b).exp
  convert hh using 1
  unfold density
  simp only [Pi.pow_apply,Nat.add_sub_cancel, Nat.cast_add,Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  rw [show 2*(n+1)=2*n+2 by omega,pow_add,pow_succ]
  ring

theorem ibp (n : ℕ) (b : ℝ) :
    (2*(n:ℝ)+1)*X n b = b*Z (n+1) b := by
  have h1 : Continuous (fun t => (2*(n:ℝ)+1)*(density n b t*cos t)) := by
    unfold density; fun_prop
  have h2 : Continuous (fun t => b*density (n+1) b t) := by unfold density; fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=π) (fun t _ => ibp_deriv n b t)
    ((h1.sub h2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  simpa only [X,Z,sin_zero,sin_pi,pow_succ,mul_zero,zero_mul,sub_zero,sub_eq_zero] using hh

theorem moment (n : ℕ) (b : ℝ) :
    Z (n+1) b ≤ 2*(Z n b-X n b) := by
  have h : Continuous (density n b) := by unfold density; fun_prop
  have h' : Continuous (density (n+1) b) := by unfold density; fun_prop
  have h'' : Continuous (fun t => density n b t*cos t) := by fun_prop
  have hc : Continuous (fun t => (2:ℝ)*(density n b t-density n b t*cos t)) := by fun_prop
  have hh : Z (n+1) b ≤ ∫ t in (0:ℝ)..π, 2*(density n b t-density n b t*cos t) := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le
      (h'.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro t _
    have he : density (n+1) b t = density n b t*sin t^2 := by
      unfold density; rw [show 2*(n+1)=2*n+2 by omega,pow_add]; ring
    have hp : 0 ≤ density n b t := by unfold density; rw [pow_mul]; positivity
    rw [he]
    have hz : sin t^2 ≤ 2*(1-cos t) := by
      linarith only [sq_nonneg (1-cos t),sin_sq_add_cos_sq t]
    linarith only [mul_le_mul_of_nonneg_left hz hp]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (h.intervalIntegrable _ _) (h''.intervalIntegrable _ _)] at hh
  exact hh

def rho (b : ℝ) := 2*b/(2*b+3)

theorem moment_rate {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ X n b ∧ X n b ≤ rho b*Z n b := by
  have hp : 0 ≤ Z (n+1) b := by
    apply intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le
    intro t; unfold density; rw [pow_mul]; positivity
  have ht := ibp n b
  have h0 : 0 ≤ X n b := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2*(n:ℝ)+1 by positivity)
    rw [ht]
    exact mul_nonneg hb hp
  refine ⟨h0,?_⟩
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold rho
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha h0,ht,
    mul_le_mul_of_nonneg_left (moment n b) hb]

theorem steps {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (hk : 8*(1+2*b/3) ≤ (k:ℝ)) :
    (rho b)^k ≤ 1/1000 := by
  have hr : 0 ≤ rho b := by unfold rho; positivity
  have ht : rho b ≤ exp (-3/(2*b+3)) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    unfold rho
    field_simp
    ring
  have he : (1000:ℝ) ≤ exp 8 := by
    have h5 : (5:ℝ)/4 ≤ exp (1/4) := by linarith only [Real.add_one_le_exp (1/4)]
    have hu := pow_le_pow_left₀ (by norm_num) h5 32
    rw [← Real.exp_natCast_mul] at hu
    norm_num at hu
    linarith only [hu]
  refine (pow_le_pow_left₀ hr ht k).trans ?_
  rw [← Real.exp_natCast_mul]
  have hx : (k:ℝ)*(-3/(2*b+3)) ≤ -8 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hk]
  apply (exp_le_exp.mpr hx).trans
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

theorem dimension (n : ℕ) : ((n:ℝ)+1)^2 ≤ (4:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (4:ℝ),Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem tail (n : ℕ) :
    ∑ i ∈ range n, (((i:ℝ)+2)^2*(1/1000:ℝ)^(i+1)) ≤ 1/200 := by
  have h (i : ℕ) : ((i:ℝ)+2)^2*(1/1000:ℝ)^(i+1) ≤ (1/250:ℝ)^(i+1) := by
    have hd := dimension (i+1)
    rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at hd
    apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1/1000:ℝ)^(i+1))).trans
    rw [← mul_pow]; norm_num
  refine (sum_le_sum fun i _ => h i).trans ?_
  have hq : (∑ i ∈ range n, (1/250:ℝ)^(i+1)) =
      (1-(1/250:ℝ)^n)/249 := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]; ring
  rw [hq]
  linarith only [show 0 ≤ (1/250:ℝ)^n by positivity]

end QRF.Clock

#print axioms QRF.Clock.ibp_deriv
#print axioms QRF.Clock.ibp
#print axioms QRF.Clock.moment
#print axioms QRF.Clock.moment_rate
#print axioms QRF.Clock.steps
#print axioms QRF.Clock.dimension
#print axioms QRF.Clock.tail
