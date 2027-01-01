module

public import Conway99.ContactWindow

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

lemma moment_spread (h : G.IsSRGWith 99 14 1 2) (c : ℚ) :
    4*c * tr (U ∘ₗ U) - 4 * tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤
      (c^2) * Module.finrank ℚ (LinearMap.range U) := by
  let S := (4*c) • U - (4 : ℚ) • (U ∘ₗ U ∘ₗ U)
  have f (X : Matrix V V ℚ) (p : X ∈ LinearMap.range U) :
      (X * U (S X)).trace ≤ (c^2) * (X * X).trace := by
    have a := range_opposed h p
    have b := reduced_signs h X
    have e := symmetric_trace (((reduced_signs h (U X)).symm.smul (2 : ℚ)).sub
      (a.symm.smul c))
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
      trace_sub,smul_eq_mul] at e
    rw [trace_mul_comm (U (U X)) X,reduced_adjoint h b (reduced_signs h _),
      reduced_adjoint h a (reduced_signs h _)] at e
    simp only [S,LinearMap.sub_apply, LinearMap.smul_apply,LinearMap.comp_apply,map_sub,
      map_smul,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]
    linarith only [e]
  have v := reduced_range_trace h S (c^2) f
  simpa only [S,LinearMap.comp_sub,LinearMap.comp_smul,map_sub,map_smul,smul_eq_mul] using v


theorem loss_budget (h : G.IsSRGWith 99 14 1 2) (z : ℚ)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2079*z ≤ 3079854 := by
  have n : (Module.finrank ℚ (LinearMap.range U) : ℚ) ≤ 1341 := by
    have s := rank_comparison h
    have w := (turned_bounds h).1
    exact_mod_cast (show Module.finrank ℚ (LinearMap.range U) ≤ 1341 by omega)
  linarith only [moment_spread h 38,fourth_trace_of_loss h z b,n,contact_moment_limit h]

theorem quartic_limit (h : G.IsSRGWith 99 14 1 2) (t z : ℚ) (s : 209 ≤ 4*t)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2772*t + (4*t-209)*(43659/2) + 64449 + 2079*z < 1205*t^2 := by
  linarith only [s,loss_budget h z b,sq_nonneg (t-209/4)]

theorem variable_limit (h : G.IsSRGWith 99 14 1 2) (t z : ℚ)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2772*t + (4*t-209)*tr (U ∘ₗ U) + 64449 + 2079*z < 1245*t^2 := by
  have n : (Module.finrank ℚ (LinearMap.range U) : ℚ) ≤ 1341 := by
    have s := rank_comparison h
    have w := (turned_bounds h).1
    exact_mod_cast (show Module.finrank ℚ (LinearMap.range U) ≤ 1341 by omega)
  let a := tr (U ∘ₗ U)
  have e : 2079*z ≤ 196*a-4*a^2/1341 := by
    have m := moment_spread h (2*a/1341)
    have r := mul_le_mul_of_nonneg_left n (sq_nonneg (2*a/1341))
    change 4*(2*a/1341)*a-4*tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤ _ at m
    have f := fourth_trace_of_loss h z b
    change _ ≤ 49*a-2079/4*z at f
    linarith only [m,r,f]
  have l : 43659/2 ≤ a := reduced_trace h
  have u : a ≤ 51975/2 := contact_moment_limit h
  change 2772*t + (4*t-209)*a + 64449 + 2079*z < _
  linarith only [e,l,u,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u),
    sq_nonneg (1245*t-2*a-1386)]

lemma scaled_quartic (h : G.IsSRGWith 99 14 1 2) (p : X ∈ LinearMap.range U) (t c : ℚ) :
    2*c*t*(X * U X).trace + (4*t-c^2)*(X * U (U X)).trace - 4*c*(X * U (U (U X))).trace -
      4*(X * U (U (U (U X)))).trace ≤ t^2 * (X * X).trace := by
  have a := range_opposed h p
  have b := reduced_signs h X
  have e := symmetric_trace ((((reduced_signs h (U X)).symm.smul (2 : ℚ)).add (b.symm.smul c)).sub
    (a.symm.smul t))
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,trace_smul,trace_sub,trace_add,smul_eq_mul] at e
  rw [trace_mul_comm (U X) X,trace_mul_comm (U (U X)) X,trace_mul_comm (U (U X)) (U X),
    reduced_adjoint h b (reduced_signs h _),reduced_adjoint h a (reduced_signs h _),
    reduced_adjoint h a (reduced_signs h _),reduced_adjoint h a (reduced_signs h _)] at e
  linarith only [e]

set_option maxHeartbeats 550000 in
lemma scaled_trace (h : G.IsSRGWith 99 14 1 2) (t c : ℚ) :
    2*c*t*tr U + (4*t-c^2)*tr (U ∘ₗ U) - 4*c*tr (U ∘ₗ U ∘ₗ U) - 4*tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤
      t^2 * Module.finrank ℚ (LinearMap.range U) := by
  let S : Module.End ℚ (Matrix V V ℚ) :=
    (2*c*t) • LinearMap.id + (4*t-c^2) • U - (4*c) • (U ∘ₗ U) - (4 : ℚ) • (U ∘ₗ U ∘ₗ U)
  have f (X : Matrix V V ℚ) (p : X ∈ LinearMap.range U) :
      (X * U (S X)).trace ≤ t^2 * (X * X).trace := by
    simp only [S,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_sub,map_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      trace_sub,trace_add,trace_smul,smul_eq_mul]
    exact scaled_quartic (X := X) h p t c
  have v := reduced_range_trace h S (t^2) f
  simpa only [S,LinearMap.comp_sub,LinearMap.comp_add,LinearMap.comp_smul,LinearMap.comp_id,
    map_sub,map_add,map_smul,smul_eq_mul] using v


theorem scaled_rank_test (h : G.IsSRGWith 99 14 1 2) (t c z : ℚ) (p : 0 ≤ c)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2772*c*t + (4*t-c^2-12*c-196)*tr (U ∘ₗ U) + 64449*c + 2079*z ≤
      t^2 * Module.finrank ℚ (LinearMap.range U) := by
  have n := scaled_trace h t c
  rw [reduced_first h] at n
  linarith only [n,mul_le_mul_of_nonneg_left (reduced_cube h) p,fourth_trace_of_loss h _ b]

theorem scaled_limit (h : G.IsSRGWith 99 14 1 2) (t c z : ℚ) (p : 0 ≤ c)
    (s : c^2+12*c+196 ≤ 4*t)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2772*c*t + (4*t-c^2-12*c-196)*tr (U ∘ₗ U) + 64449*c + 2079*z < 1283*t^2 := by
  have n := mul_le_mul_of_nonneg_left (contact_moment_limit h) (sub_nonneg.mpr s)
  linarith only [n,p,s,loss_budget h z b,sq_nonneg c,sq_nonneg (t-49),sq_nonneg (t-49-2*c)]

theorem rank_thresholds (h : G.IsSRGWith 99 14 1 2) :
    (Module.finrank ℚ (balancedSpace G) ≤ 99 + Module.finrank ℚ (silent G) ↔
      1287 ≤ Module.finrank ℚ (LinearMap.range U)) ∧
    (Module.finrank ℚ (balancedSpace G) ≤ 99 ↔
      1287 + Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (LinearMap.range U)) ∧
    Module.finrank ℚ (LinearMap.range U) ≤ 1341 := by
  have t := rank_comparison h
  have r := (turned_bounds h).1
  omega

end Conway99.Correspondence
