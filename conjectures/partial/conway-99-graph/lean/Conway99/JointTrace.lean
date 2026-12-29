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

local notation "Z" => doubleMove G
local notation "F" => projF G
local notation "D" => negativeLayer G

lemma shift_sandwich (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    A * L X * (A+1) = (12 : ℚ) • L X + (2 : ℚ) • (J * X * (A+1) + A * X * J) := by
  have t : A * (A+1) = (12 : ℚ) • (1 : Matrix V V ℚ) + (2 : ℚ) • J := by
    rw [Matrix.mul_add,Matrix.mul_one,adjMatrix_sq_rat h]
    module
  rw [shift_apply,Matrix.mul_add A,Matrix.mul_add A,← Matrix.mul_assoc A A,adjMatrix_sq_rat h,
    Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc A (X * A),Matrix.mul_assoc X A,t]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_smul,Matrix.mul_assoc]
  module

lemma shift_overlap (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    overlap G d (L d) = 24 := by
  have s := impulse_symm x y u v
  have a : (d * (J * d * (A+1))).trace = -4 := by
    rw [← Matrix.mul_assoc d,← Matrix.mul_assoc d,trace_mul_cycle,← Matrix.mul_assoc _ d J,
      triple_load s,loads_mul,add_mulVec,one_mulVec,dotProduct_add,impulse_adjacent h q,
      impulse_score q]
    norm_num
  rw [overlap,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A,shift_sandwich h,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_add,trace_add,trace_smul,
    trace_smul,trace_add,trace_mul_comm d (L d),self_shift_trace h q,a,
    load_trace s,loads_mul,impulse_adjacent h q]
  norm_num

lemma contact_overlap (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (s : Opposed G Y) :
    2 * overlap G X Y = 2 * (Z X * Y).trace + (T X * Y).trace - (X * Y).trace := by
  have a : (X * A * Y).trace = (A * X * Y).trace := by
    conv_lhs => rw [← trace_transpose,transpose_mul,transpose_mul,
      TriangleForest.adjMatrix_transpose,p.symm.eq,s.symm.eq,← Matrix.mul_assoc,trace_mul_cycle,
      trace_mul_cycle]
  rw [overlap,Matrix.mul_add,Matrix.mul_one,trace_add,trace_mul_cycle,
    ← Matrix.mul_assoc A X A,
    double_apply,contact_apply,(sign_proj h).map_id _ p,sign_test h s,sign_test h s,
    shift_apply,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,a]
  ring

theorem joint_energy (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    2 * (Z d * T d).trace + (T d * T d).trace ≤ 12 := by
  have f : (d * T d).trace = 4 := by
    rw [trace_impulse (contact_signs h _) q,contact_apply,(sign_proj h).map_id _ (impulse_signs h q),
      self_contact h q,mul_one]
  have z : overlap G d ((2 : ℚ) • T d) = 2 * overlap G d (T d) := by
    rw [overlap,overlap,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  have s := reflected_impulse h q
  rw [reflection_apply,overlap_sub_right,shift_overlap h q,z,
    contact_overlap h (impulse_signs h q) (contact_signs h _),f] at s
  linarith only [s]

lemma double_contact_trace (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (Z d * T d).trace = 16 * Z (T (Matrix.single x y 1)) x y := by
  rw [double_adjoint h,trace_impulse (double_signs h _) q,← impulse_projection h q,
    map_smul,map_smul,contact_factor h, Matrix.smul_apply, smul_eq_mul]
  ring

theorem joint_trace (h : G.IsSRGWith 99 14 1 2) :
    2 * tr (Z ∘ₗ T) + tr (T ∘ₗ T) ≤ 6237 := by
  have t : tr ((2 : ℚ) • (Z ∘ₗ T) + T ∘ₗ T) ≤ 8316 * (12/16) := by
    apply trace_across_le h
    · intro X x y
      exact (show Opposed G ((2 : ℚ) • Z (T X) + T (T X)) from
        (signs G).add_mem ((signs G).smul_mem _ (double_signs h _)) (contact_signs h _)).out
    intro x y m
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have e := joint_energy h q
    rw [contact_impulse_trace h q,double_contact_trace h q] at e
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linarith only [e]
  rw [map_add,map_smul,smul_eq_mul] at t
  linarith only [t]

lemma contact_negative (h : G.IsSRGWith 99 14 1 2) : T ∘ₗ D = (9 : ℚ) • D := by
  apply LinearMap.ext
  intro X
  obtain ⟨f,w⟩ := negative_range (G := G) (X := D X) ⟨X,rfl⟩
  have a := LinearMap.congr_fun (contact_potential h) (F *ᵥ f)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,negative_half h,map_smul] at a
  rw [LinearMap.comp_apply,LinearMap.smul_apply,w,a]

end Conway99.Correspondence
