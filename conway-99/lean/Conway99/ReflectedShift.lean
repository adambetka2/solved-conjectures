module

public import Conway99.ImpulseLoad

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

lemma reflection_symm (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) :
    (reflection G X).IsSymm :=
  (shift_symm s).sub ((contact_signs h X).symm.smul (2 : ℚ))

lemma reflection_norm (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    (reflection G X * reflection G X).trace = (L X * L X).trace := by
  have t : T X = P (L X) := by rw [contact_apply, (sign_proj h).map_id _ p]
  have z : (T X * T X).trace = (L X * T X).trace := by
    conv_lhs => arg 1; lhs; rw [t]
    exact sign_test h (contact_signs h X) _
  rw [reflection_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_sub, trace_smul, trace_smul,
    trace_sub, trace_smul, trace_mul_comm (T X) (L X), z]
  simp only [smul_eq_mul]
  ring

lemma square_shift (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    L (L X) = (25 : ℚ) • X + A * X + X * A + (2 : ℚ) • (A * X * A) +
      (2 : ℚ) • (X * J + J * X) := by
  rw [shift_apply, shift_apply, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    ← Matrix.mul_assoc, adjMatrix_sq_rat h, Matrix.mul_assoc X A A, adjMatrix_sq_rat h,
    ← Matrix.mul_assoc A X A, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one,Matrix.one_mul]
  module

lemma sandwich_entry (X Y : Matrix V V ℚ) (i j a b : V) :
    (X * Matrix.single a b (1 : ℚ) * Y) i j = X i a * Y b j := by
  rw [Matrix.mul_apply, sum_eq_single b]
  · rw [mul_single_apply_same,mul_one]
  · exact fun k _ n => by rw [mul_single_apply_of_ne _ _ _ _ _ n,zero_mul]
  · simp

lemma sandwich_impulse (i j : V) :
    (A * d * A) i j = A i x * A y j + A i y * A x j - A i u * A v j - A i v * A u j := by
  simp only [impulse,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.add_apply,
    Matrix.sub_apply,sandwich_entry]

lemma impulse_shift_twice (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    L (L d) x y = 25 := by
  have s (p : circuit G x u y v) : L d x y = 1 := by
    rw [impulse_shift p (Diagonal.mem_across.mpr ⟨p.1,p.missing h⟩),
      ite_eq_left rfl]
    simp
  have t := s q
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,impulse_value q] at t
  have z : (A * d * A) x y = -2 := by
    rw [sandwich_impulse]
    norm_num [q.missing h,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1.symm,q.2.2.2.2.2.symm]
  have w : loads V d x = 1 ∧ loads V d y = 1 := by
    simp [impulse_load,q.1,q.1.symm,q.2.2.1.ne,q.2.2.2.1.ne.symm,
      q.2.2.2.2.1.ne,q.2.2.2.2.2.ne.symm]
  simp only [square_shift h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, impulse_value q,z,
    loads_ones,symmetric_load (impulse_symm _ _ _ _),w.1,w.2]
  linarith

lemma impulse_shift_norm (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (reflection G d * reflection G d).trace = 100 := by
  have t := impulse_shift_twice h q.rot
  rw [impulse_turn, map_neg, map_neg, Matrix.neg_apply] at t
  have s : (L (L d)).IsSymm := shift_symm (shift_symm (impulse_symm _ _ _ _))
  rw [reflection_norm h (impulse_signs h q),shift_pairing]
  generalize e : L (L d) = Y at *
  have f := impulse_shift_twice h q
  rw [e] at f
  simp only [impulse, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, trace_single_mul,
    one_smul,s.apply x y,s.apply u v,f]
  linarith

lemma bracket_shift (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    commutator G (L X) = (2 : ℚ) • (J * X - X * J) := by
  rw [← commutator_difference h, commutator_apply, shift_apply, shift_apply, commutator_apply,
    Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc A X A]
  abel

omit [DecidableEq V] in
lemma bracket_energy_formula (X : Matrix V V ℚ) :
    (commutator G X * commutator G X).trace =
      2 * (X * A * X * A).trace - 2 * (X * (X * (A * A))).trace := by
  have t : (A * X * (A * X)).trace = (X * A * (X * A)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have z : (X * A * (A * X)).trace = (X * (X * (A * A))).trace := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A A,← Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_assoc X X]
  rw [commutator_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,
    trace_sub,t,z,trace_mul_comm (A * X) (X * A),z]
  simp only [Matrix.mul_assoc]
  ring

def overlap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℚ) : ℚ :=
  (X * G.adjMatrix ℚ * Y * (G.adjMatrix ℚ + 1)).trace

lemma bracket_overlap (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) :
    (commutator G X * commutator G X).trace =
      2 * overlap G X X - 24 * (X * X).trace - 4 * (loads V X ⬝ᵥ loads V X) := by
  rw [bracket_energy_formula,adjMatrix_sq_rat h]
  have t : (X * A * X).trace = (X * (X * A)).trace := by
    rw [trace_mul_cycle,Matrix.mul_assoc]
  simp only [overlap,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    trace_add,trace_sub,trace_smul,smul_eq_mul,load_trace s,t]
  ring

lemma reflected_bracket (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (commutator G (reflection G d) * commutator G (reflection G d)).trace =
      2 * overlap G (reflection G d) (reflection G d) - 3184 := by
  rw [bracket_overlap h (reflection_symm h (impulse_symm _ _ _ _)),impulse_shift_norm h q,
    reflected_load h q]
  ring

end Conway99.Correspondence
