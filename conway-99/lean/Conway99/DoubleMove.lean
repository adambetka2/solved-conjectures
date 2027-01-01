module

public import Conway99.MatchedImpulse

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

open Diagonal

def doubleMove (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := signProjection G (G.adjMatrix ℚ * signProjection G X * G.adjMatrix ℚ)
  map_add' X Y := by rw [map_add,Matrix.mul_add,Matrix.add_mul,map_add]
  map_smul' c X := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul,RingHom.id_apply]

local notation "Z" => doubleMove G

lemma double_apply (X : Matrix V V ℚ) : Z X = P (A * P X * A) := rfl

lemma double_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    Opposed G (Z X) := (sign_proj h).map_mem _

lemma double_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : Z (P X) = Z X := by
  rw [double_apply,double_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem _)]

lemma double_adjoint (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    (Z X * Y).trace = (X * Z Y).trace := by
  rw [double_apply,double_apply,sign_adjoint h,← sign_adjoint h X,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_cycle',← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ (P X),Matrix.mul_assoc (P X)]

lemma double_mixed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G) :
    Z X = (-12 : ℚ) • X := by
  have t : L X = 0 := p.2.2
  have s : Opposed G X := p.1
  have f := shift_centered h t
  have u : A * X * A = (-12 : ℚ) • X := by
    have e := congrArg (fun M => M * A) t
    rw [shift_apply,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc X A A,adjMatrix_sq_rat h,
      Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,f,
      smul_zero,add_zero,Matrix.zero_mul] at e
    linear_combination (norm := module) e
  rw [double_apply,(sign_proj h).map_id _ s,u,map_smul,(sign_proj h).map_id _ s]

lemma double_local (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    Z d x y = -2 := by
  have e : (A * d * A) x y = -2 := by
    rw [sandwich_impulse]
    simp [q.missing h,q.2.2.1,q.2.2.2.2.2.symm,q.2.2.2.1,q.2.2.2.2.1.symm]
    norm_num
  have f : (A * d * A) u v = 2 := by
    rw [sandwich_impulse]
    simp [q.rot.missing h,q.2.2.1.symm,q.2.2.2.2.2.symm,
      q.2.2.2.1,q.2.2.2.2.1]
    norm_num
  have s : (A * d * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(impulse_symm _ _ _ _).eq,
      Matrix.mul_assoc]
  rw [double_apply,(sign_proj h).map_id _ (impulse_signs h q),sign_circuit h _ q,
    s.apply x y,s.apply u v,e,f]
  norm_num

lemma double_second (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    Z (Z d) x y ≤ 114 := by
  rw [double_apply,(sign_proj h).map_id _ (double_signs h _),double_apply,
    (sign_proj h).map_id _ (impulse_signs h q)]
  exact matched_return h q

theorem double_energy (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (Z d * Z d).trace ≤ 456 := by
  rw [double_adjoint h,trace_impulse (double_signs h _) q]
  linarith only [double_second h q]

lemma double_trace (h : G.IsSRGWith 99 14 1 2) : tr Z = -4158 := by
  have e {x y : V} (m : y ∈ across G x) : Z (Matrix.single x y 1) x y = -1/2 := by
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have t := double_local h q
    rw [← impulse_projection h q,map_smul,double_factor h, Matrix.smul_apply,smul_eq_mul] at t
    linarith only [t]
  rw [trace_across (G := G) (fun X _ _ => (double_signs h X).out)]
  calc
    _ = ∑ x, ∑ _y ∈ across G x, (-1/2 : ℚ) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ m => e m
    _ = -4158 := by simp only [sum_const,count_across h,nsmul_eq_mul,card_univ,h.card]; norm_num

theorem double_moment (h : G.IsSRGWith 99 14 1 2) : tr (Z ∘ₗ Z) ≤ 237006 := by
  have t : tr (Z ∘ₗ Z) ≤ 8316 * (114/4) := by
    apply trace_across_le h _ fun X _ _ => (double_signs h (Z X)).out
    intro x y m
    obtain ⟨u,v,q⟩ := circuit_of_across h m
    have e := double_second h q
    rw [← impulse_projection h q,map_smul,map_smul,double_factor h,
      Matrix.smul_apply,smul_eq_mul] at e
    rw [LinearMap.comp_apply]
    linarith only [e]
  linarith only [t]

end Conway99.Correspondence
