import Hamiltonian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
open Real Finset
namespace QRF.Local
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem conflict (A : Baths I H) (c : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ c i j)
    (edge : ∀ i j, ¬ A.Independent i j → 1 ≤ c i j) :
    A.Mix c := by
  intro i j _ x
  by_cases h : A.Independent i j
  · rw [← h,A.reset,map_zero,norm_zero]
    exact mul_nonneg (hn i j) (norm_nonneg _)
  apply (A.contract j _).2.trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (edge i j h)
    (norm_nonneg (A.Q i (A.P j x)))

theorem derivative_mix (A : Baths I H) (β : I → I → ℝ)
    (hb : ∀ i j, 0 ≤ β i j)
    (energy : ∀ i j, i ≠ j → ∀ x : H, ∃ d : ℝ,
      3*‖A.Q j (A.P i (A.P j x))‖^2 ≤ d ∧
      4*d ≤ (β i j)^2*‖A.Q i (A.P j x)‖^2) :
    A.Mix (fun i j => min 1 (β i j/√12)) := by
  intro i j hij x
  obtain ⟨d,h1,h2⟩ := energy i j hij x
  have he : A.Q j (A.P i (A.P j x)) = -A.Q j (A.Q i (A.P j x)) := by
    rw [Baths.P,map_sub,A.reset,zero_sub]
  rw [he,norm_neg] at h1
  rw [min_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
  refine le_min (A.contract j _).2 ?_
  have hn := hb i j
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,sq_sqrt (by norm_num)]
  linarith only [h1,h2]

theorem tilt_event (p v : ℝ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hc : ContinuousOn p (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Ioo 0 1, HasDerivAt p (v t) t)
    (cov : ∀ t ∈ Set.Ioo 0 1, (v t)^2 ≤ p t*(1-p t)*B^2) :
    |p 1-p 0| ≤ B/2 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope p v (by norm_num) hc h
  have hv := cov t ht
  rw [he,sub_zero,div_one] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hv,sq_nonneg ((p t-1/2)*B)]

theorem heat_mode (n : ℕ) :
    exp (-(16/3)*((n:ℝ)*(n+2)/2)) ≤ (1/1000:ℝ)^n := by
  have he : (1000:ℝ) ≤ exp 8 := by
    have h5 : (5:ℝ)/4 ≤ exp (1/4) := by linarith only [Real.add_one_le_exp (1/4)]
    have hu := pow_le_pow_left₀ (by norm_num) h5 32
    rw [← Real.exp_natCast_mul] at hu
    norm_num at hu
    linarith only [hu]
  have h : exp (-8) ≤ 1/1000 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h n)
  rw [← Real.exp_natCast_mul,exp_le_exp]
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem heat_tail (N : ℕ) :
    ∑ i ∈ range N, (((i:ℝ)+2)^2*exp (-(16/3)*(((i:ℝ)+1)*(i+1+2)/2))) ≤ 1/200 := by
  refine le_trans ?_ (Clock.tail N)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simpa only [Nat.cast_add,Nat.cast_one] using heat_mode (i+1)

end QRF.Local

#print axioms QRF.Local.conflict
#print axioms QRF.Local.derivative_mix
#print axioms QRF.Local.tilt_event
#print axioms QRF.Local.heat_mode
#print axioms QRF.Local.heat_tail
