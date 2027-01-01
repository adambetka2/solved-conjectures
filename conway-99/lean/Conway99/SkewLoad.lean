module

public import Conway99.DoubleMove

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

omit [DecidableEq V] in
lemma skew_square_load (w : Wᵀ = -W) :
    (W * (W * J)).trace = -(loads V W ⬝ᵥ loads V W) := by
  have t : (Wᵀ * (W * J)).trace = loads V W ⬝ᵥ loads V W := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := Wᵀ),transpose_apply,
      loads_ones]
    rw [sum_comm]
    simp only [← sum_mul,← loads_apply,dotProduct]
  rw [w,Matrix.neg_mul,trace_neg] at t
  exact neg_eq_iff_eq_neg.mp t

omit [DecidableEq V] in
lemma skew_load_bound (h : G.IsSRGWith 99 14 1 2) (w : Wᵀ = -W) (z : J * W * J = 0) :
    99 * (W * W).trace ≤ -2 * (loads V W ⬝ᵥ loads V W) := by
  let R := W * J + J * W
  have s : Rᵀ = -R := by
    simp only [R,transpose_add,transpose_mul,w,onesMatrix_transpose,Matrix.mul_neg,Matrix.neg_mul]
    abel
  have r : (W * R).trace = -2 * (loads V W ⬝ᵥ loads V W) := by
    rw [show R = W * J + J * W from rfl,Matrix.mul_add,trace_add,
      ← Matrix.mul_assoc W J W,trace_mul_comm (W * J),skew_square_load w]
    ring
  have u : (R * R).trace = 99 * (W * R).trace := by
    have a : R * J = (99 : ℚ) • (W * J) := by
      rw [show R = W * J + J * W from rfl,Matrix.add_mul,z,add_zero,Matrix.mul_assoc,ones_mul_ones h,
        Matrix.mul_smul]
    have b : J * R = (99 : ℚ) • (J * W) := by
      rw [show R = W * J + J * W from rfl,Matrix.mul_add,← Matrix.mul_assoc,z,
        zero_add,← Matrix.mul_assoc,ones_mul_ones h,Matrix.smul_mul]
    have e : R * J + J * R = (99 : ℚ) • R := by rw [a,b,← smul_add]
    nth_rw 1 [show R = W * J + J * W from rfl]
    rw [Matrix.add_mul,trace_add,Matrix.mul_assoc,trace_mul_cycle,trace_mul_comm (R * J),← trace_add,← Matrix.mul_add,
      add_comm (J * R),e,Matrix.mul_smul,trace_smul,smul_eq_mul]
  have n := trace_squares_nonneg ((99 : ℚ) • W - R)
  rw [transpose_sub,transpose_smul,w,s,smul_neg,neg_sub_neg,← neg_sub,Matrix.neg_mul,trace_neg] at n
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,
    smul_eq_mul,trace_mul_comm R W] at n
  linarith only [n,r,u]

omit [DecidableEq V] in
lemma bracket_load (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    loads V (commutator G X) = A *ᵥ loads V X - (14 : ℚ) • loads V X := by
  have f : loads V (X * A) = (14 : ℚ) • loads V X := by
    funext i
    rw [← loads_ones _ i i,Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_apply,
      loads_ones,Pi.smul_apply]
  rw [commutator_apply,map_sub,loads_mul,f]

omit [DecidableEq V] in
lemma bracket_bound (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm)
    (e : A *ᵥ loads V X = (-4 : ℚ) • loads V X) :
    99 * (commutator G X * commutator G X).trace ≤ -648 * (loads V X ⬝ᵥ loads V X) := by
  have w : (commutator G X)ᵀ = -commutator G X := by
    rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,s.eq,adjMatrix_transpose,neg_sub]
  have z : J * commutator G X * J = 0 := by
    have t := congrArg transpose (adjMatrix_mul_ones h)
    rw [transpose_mul,transpose_smul,onesMatrix_transpose,adjMatrix_transpose] at t
    rw [commutator_apply,Matrix.mul_sub,← Matrix.mul_assoc,t,Matrix.smul_mul,Matrix.sub_mul,
      Matrix.mul_assoc J,Matrix.mul_assoc X A J,adjMatrix_mul_ones h,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,sub_self]
  have n := skew_load_bound h w z
  rw [bracket_load h,e,← sub_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at n
  linarith only [n]

lemma double_potential_bound (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (e : A *ᵥ loads V X = (-4 : ℚ) • loads V X)
    (t : T X = (9 : ℚ) • X) (w : 4 * (loads V X ⬝ᵥ loads V X) = 135 * (X * X).trace) :
    (X * doubleMove G X).trace ≤ (-769/22) * (X * X).trace := by
  have n := bracket_bound h p.symm e
  have b : (L X * X).trace = 9 * (X * X).trace := by
    rw [contact_apply,(sign_proj h).map_id _ p] at t
    rw [← sign_test h p,t,Matrix.smul_mul,trace_smul,smul_eq_mul]
  have r : (A * X * X).trace = (X * A * X).trace := by
    rw [trace_mul_cycle]
  rw [shift_apply,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,r] at b
  rw [bracket_overlap h p.symm,overlap,Matrix.mul_add,Matrix.mul_one,trace_add,
    Matrix.mul_assoc (X * A) X A,Matrix.mul_assoc X A,← Matrix.mul_assoc A X A] at n
  rw [double_apply,(sign_proj h).map_id _ p,trace_mul_comm,sign_test h p,trace_mul_comm]
  linarith only [n,b,w]

end Conway99.Correspondence
