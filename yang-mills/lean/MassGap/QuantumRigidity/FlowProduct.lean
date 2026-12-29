module

public import MassGap.QuantumRigidity.SUNCap
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped Matrix Matrix.Norms.Frobenius
open Matrix Filter Topology
namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

theorem right_unitary_norm (a : SUN N) (A : Mat N) :
    ‖A*a.val‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul]
  have h : (a⁻¹).val = a.valᴴ := rfl
  rw [← h, left_unitary_norm, Matrix.frobenius_norm_conjTranspose]

theorem power_difference_bound (a b : SUN N) (n : ℕ) :
    ‖(a^n).val-(b^n).val‖ ≤ (n:ℝ)*‖a.val-b.val‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    change ‖(a^n).val*a.val-(b^n).val*b.val‖ ≤ _
    have h : (a^n).val*a.val-(b^n).val*b.val =
        (a^n).val*(a.val-b.val)+((a^n).val-(b^n).val)*b.val := by
      rw [mul_sub,sub_mul]
      abel
    rw [h]
    calc
      _ ≤ ‖(a^n).val*(a.val-b.val)‖ + ‖((a^n).val-(b^n).val)*b.val‖ := norm_add_le _ _
      _ = ‖a.val-b.val‖ + ‖(a^n).val-(b^n).val‖ := by
        rw [left_unitary_norm,right_unitary_norm]
      _ ≤ _ := by
        push_cast at ih ⊢
        nlinarith only [ih]

def flowProduct (xs : List (sunLieAlgebra N)) (t : ℝ) : SUN N :=
  (xs.map (fun X => lieFlow X t)).prod

theorem flowProduct_nil (t : ℝ) : flowProduct ([] : List (sunLieAlgebra N)) t = 1 := rfl

theorem flowProduct_cons (X : sunLieAlgebra N) (xs : List (sunLieAlgebra N)) (t : ℝ) :
    flowProduct (X::xs) t = lieFlow X t*flowProduct xs t := rfl

theorem flowProduct_zero (xs : List (sunLieAlgebra N)) : flowProduct xs 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons X xs ih => rw [flowProduct_cons,lieFlow_zero,ih,mul_one]

theorem flowProduct_deriv_zero (xs : List (sunLieAlgebra N)) :
    HasDerivAt (fun t : ℝ => (flowProduct xs t).val) xs.sum.val 0 := by
  induction xs with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (1:Mat N)) 0 0
    exact hasDerivAt_const _ _
  | cons X xs ih =>
    have h := (lieFlow_deriv_zero X).mul ih
    convert h using 1 <;> try rfl
    simp only [List.sum_cons,Submodule.coe_add,lieFlow_zero,flowProduct_zero,
      Submonoid.coe_one,mul_one,one_mul]

theorem lieFlow_pow (X : sunLieAlgebra N) (n : ℕ) (t : ℝ) :
    (lieFlow X t)^n = lieFlow X ((n:ℝ)*t) := by
  induction n with
  | zero => simp [lieFlow_zero]
  | succ n ih =>
    rw [pow_succ,ih,← lieFlow_add]
    congr 1
    push_cast
    ring

theorem tendsto_inv_nat_succ_punctured :
    Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ)⁻¹)) atTop (𝓝[≠] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp h
  · exact Eventually.of_forall (fun n => by
      have hn : (0:ℝ) < ((n:ℝ)+1) := by positivity
      simp [hn.ne'])

theorem flowProduct_slope (xs : List (sunLieAlgebra N)) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ) *
      ‖(flowProduct xs (((n+1:ℕ):ℝ)⁻¹)).val-
        (lieFlow xs.sum (((n+1:ℕ):ℝ)⁻¹)).val‖) atTop (𝓝 (0:ℝ)) := by
  have hd := (flowProduct_deriv_zero xs).sub (lieFlow_deriv_zero xs.sum)
  rw [sub_self] at hd
  have hs := hd.tendsto_slope_zero.comp tendsto_inv_nat_succ_punctured
  have hn := hs.norm
  simpa only [zero_add,Pi.sub_apply,flowProduct_zero,lieFlow_zero,sub_self,sub_zero,
    inv_inv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((0:ℕ):ℝ)),norm_zero,
    Nat.abs_cast,Function.comp_apply] using hn

theorem flowProduct_trotter (xs : List (sunLieAlgebra N)) :
    Tendsto (fun n : ℕ => ((flowProduct xs (((n+1:ℕ):ℝ)⁻¹))^(n+1)).val)
      atTop (𝓝 (lieFlow xs.sum 1).val) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => ?_) (flowProduct_slope xs)
  have he : (lieFlow xs.sum (((n+1:ℕ):ℝ)⁻¹))^(n+1) = lieFlow xs.sum 1 := by
    rw [lieFlow_pow,mul_inv_cancel₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]
  rw [← he]
  exact power_difference_bound _ _ _

end SUNRigidity
end YMMassGap
