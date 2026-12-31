module

public import Conway99.FourthTrace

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

lemma quartic_test (h : G.IsSRGWith 99 14 1 2) (p : X ∈ LinearMap.range U) (t : ℚ) :
    2*t*(X * U X).trace + (4*t-1)*(X * U (U X)).trace - 4*(X * U (U (U X))).trace -
      4*(X * U (U (U (U X)))).trace ≤ t^2 * (X * X).trace := by
  have a := range_opposed h p
  have b := reduced_signs h X
  have e := symmetric_trace ((((reduced_signs h (U X)).symm.smul (2 : ℚ)).add b.symm).sub
    (a.symm.smul t))
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,trace_smul,trace_sub,trace_add,smul_eq_mul] at e
  rw [trace_mul_comm (U X) X,trace_mul_comm (U (U X)) X,trace_mul_comm (U (U X)) (U X),
    reduced_adjoint h b (reduced_signs h _),reduced_adjoint h a (reduced_signs h _),
    reduced_adjoint h a (reduced_signs h _),reduced_adjoint h a (reduced_signs h _)] at e
  linarith only [e]

set_option maxHeartbeats 550000 in
lemma quartic_trace (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    2*t*tr U + (4*t-1)*tr (U ∘ₗ U) - 4*tr (U ∘ₗ U ∘ₗ U) - 4*tr (U ∘ₗ U ∘ₗ U ∘ₗ U) ≤
      t^2 * Module.finrank ℚ (LinearMap.range U) := by
  let S : Module.End ℚ (Matrix V V ℚ) :=
    (2*t) • LinearMap.id + (4*t-1) • U - (4 : ℚ) • (U ∘ₗ U) - (4 : ℚ) • (U ∘ₗ U ∘ₗ U)
  have f (X : Matrix V V ℚ) (p : X ∈ LinearMap.range U) :
      (X * U (S X)).trace ≤ t^2 * (X * X).trace := by
    simp only [S,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_sub,map_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      trace_sub,trace_add,trace_smul,smul_eq_mul]
    exact quartic_test (X := X) h p t
  have v := reduced_range_trace h S (t^2) f
  simpa only [S,LinearMap.comp_sub,LinearMap.comp_add,LinearMap.comp_smul,LinearMap.comp_id,
    map_sub,map_add,map_smul,smul_eq_mul] using v

theorem quartic_rank_test (h : G.IsSRGWith 99 14 1 2) (t z : ℚ) (s : 209 ≤ 4*t)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v → z ≤ fourthLoss G (impulse x y u v)) :
    2772*t + (4*t-209)*(43659/2) + 64449 + 2079*z ≤
      t^2 * Module.finrank ℚ (LinearMap.range U) := by
  have u := quartic_trace h t
  rw [reduced_first h] at u
  linarith only [u,reduced_cube h,fourth_trace_of_loss h _ b,
    mul_le_mul_of_nonneg_left (reduced_trace h) (sub_nonneg.mpr s)]

theorem rank_of_overlap (h : G.IsSRGWith 99 14 1 2) (t z : ℚ) (s : 209 ≤ 4*t)
    (b : ∀ ⦃x u y v⦄, circuit G x u y v →
      let W := reflection G (impulse x y u v)
      overlap G W W ≤ z) :
    2772*t + (4*t-209)*(43659/2) + 64449 + 2079*(881/2-z/2) ≤
      t^2 * Module.finrank ℚ (LinearMap.range U) := by
  apply quartic_rank_test h _ _ s
  intro x u y v q
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (b q) (by norm_num)) _)
    (fourth_loss_floor h q)

end Conway99.Correspondence
