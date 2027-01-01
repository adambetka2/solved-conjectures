module

public import Conway99.ReflectedOverlap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma fourth_spread (h : G.IsSRGWith 99 14 1 2) :
    196 * tr (U ∘ₗ U) - 4 * tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤
      2401 * Module.finrank ℚ (LinearMap.range U) := by
  let S := (196 : ℚ) • U - (4 : ℚ) • (U ∘ₗ U ∘ₗ U)
  have f (X : Matrix V V ℚ) (p : X ∈ LinearMap.range U) :
      (X * U (S X)).trace ≤ 2401 * (X * X).trace := by
    have a := range_opposed h p
    have b := reduced_signs h X
    have e := symmetric_trace (((reduced_signs h (U X)).symm.smul (2 : ℚ)).sub
      (a.symm.smul (49 : ℚ)))
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
      trace_sub,smul_eq_mul] at e
    rw [trace_mul_comm (U (U X)) X,reduced_adjoint h b (reduced_signs h _),
      reduced_adjoint h a (reduced_signs h _)] at e
    simp only [S,LinearMap.sub_apply, LinearMap.smul_apply,LinearMap.comp_apply,map_sub,
      map_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
    linarith only [e]
  have v := reduced_range_trace h S 2401 f
  simpa only [S,LinearMap.comp_sub,LinearMap.comp_smul,map_sub,map_smul,smul_eq_mul] using v

theorem fourth_loss_ceiling (h : G.IsSRGWith 99 14 1 2) (z : ℚ)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2079*z ≤ 2401*1343 := by
  have n : (Module.finrank ℚ (LinearMap.range U) : ℚ) ≤ 1343 := by
    have s := rank_comparison h
    have w := surplus_lower h
    exact_mod_cast (show Module.finrank ℚ (LinearMap.range U) ≤ 1343 by omega)
  linarith only [fourth_spread h,fourth_trace_of_loss h z b,n]

theorem quartic_test_ceiling (h : G.IsSRGWith 99 14 1 2) (t z : ℚ) (s : 209 ≤ 4*t)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2772*t + (4*t-209)*(43659/2) + 64449 + 2079*z < 1258*t^2 := by
  linarith only [s,fourth_loss_ceiling h z b,sq_nonneg (t-209/4)]

end Conway99.Correspondence
