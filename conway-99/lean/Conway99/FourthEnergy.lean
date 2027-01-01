module

public import Conway99.ReflectedShift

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

def contactDefect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) :=
  shift G (contact G X) - (X * onesMatrix V + onesMatrix V * X)

lemma contact_defect_apply (X : Matrix V V ℚ) : contactDefect G X = L (T X) - (X * J + J * X) := rfl

lemma defect_symm (h : G.IsSRGWith 99 14 1 2) (p : X.IsSymm) :
    (contactDefect G X).IsSymm := by
  apply (shift_symm (contact_signs h X).symm).sub
  change (X * J + J * X)ᵀ = _
  rw [transpose_add,transpose_mul,transpose_mul,p.eq,onesMatrix_transpose,add_comm]

omit [DecidableEq V] in
lemma triple_load (s : X.IsSymm) (Y : Matrix V V ℚ) :
    (Y * J * X).trace = loads V X ⬝ᵥ loads V Y := by
  rw [trace_mul_comm,load_trace s]

omit [DecidableEq V] in
lemma trace_frob_cross (X Y : Matrix V V ℚ) :
    (X * Yᵀ).trace = (Y * Xᵀ).trace := by
  conv_lhs => rw [← trace_transpose,transpose_mul,transpose_transpose]

omit [DecidableEq V] in
lemma trace_difference_norm (X Y : Matrix V V ℚ) :
    ((X - Y) * (X - Y)ᵀ).trace =
      (X * Xᵀ).trace - 2 * (X * Yᵀ).trace + (Y * Yᵀ).trace := by
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,
    trace_sub,trace_frob_cross Y X]
  ring

lemma square_right (h : G.IsSRGWith 99 14 1 2) :
    ((2 : ℚ) • A + 1) * ((2 : ℚ) • A + 1) = (49 : ℚ) • (1 : Matrix V V ℚ) + (8 : ℚ) • J := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul, Matrix.smul_mul,Matrix.mul_smul,
    adjMatrix_sq_rat h]
  module

lemma field_norm (h : G.IsSRGWith 99 14 1 2) (p : X.IsSymm) (s : Y.IsSymm) :
    let F := Y * ((2 : ℚ) • A + 1) - (2 : ℚ) • (X * J)
    (F * Fᵀ).trace = 49 * (Y * Y).trace + 8 * (loads V Y ⬝ᵥ loads V Y) -
      116 * (loads V X ⬝ᵥ loads V Y) + 396 * (loads V X ⬝ᵥ loads V X) := by
  let M := (2 : ℚ) • A + 1
  have t : Mᵀ = M := by
    simp only [M,transpose_add,transpose_smul,TriangleForest.adjMatrix_transpose,transpose_one]
  have z : M * J = (29 : ℚ) • J := by
    rw [show M = (2 : ℚ) • A + 1 from rfl,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,adjMatrix_mul_ones h]
    module
  have b : M * M = (49 : ℚ) • (1 : Matrix V V ℚ) + (8 : ℚ) • J := square_right h
  change ((Y * M - (2 : ℚ) • (X * J)) * (Y * M - (2 : ℚ) • (X * J))ᵀ).trace = _
  rw [trace_difference_norm,transpose_mul,t,s.eq,transpose_smul,transpose_mul,
    onesMatrix_transpose,p.eq,← Matrix.mul_assoc,Matrix.mul_assoc Y M M,b,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc (Y * M) J X,← Matrix.mul_assoc (X * J) J X,
    Matrix.mul_assoc Y M J,Matrix.mul_assoc X J J, z,ones_mul_ones h,
    trace_add,trace_smul,smul_eq_mul,triple_load s,triple_load p]
  ring

lemma reflection_fields (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    T X * ((2 : ℚ) • A + 1) - (2 : ℚ) • (X * J) =
      contactDefect G X + (1/2 : ℚ) • commutator G (reflection G X) := by
  rw [contact_defect_apply,reflection_apply,map_sub,map_smul,bracket_shift h,commutator_apply,
    shift_apply,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
  module

omit [DecidableEq V] in
lemma symmetric_skew_norm (p : X.IsSymm) (s : Yᵀ = -Y) :
    ((X + (1/2 : ℚ) • Y) * (X + (1/2 : ℚ) • Y)ᵀ).trace =
      (X * X).trace - (Y * Y).trace / 4 := by
  simp only [transpose_add,transpose_smul,p.eq,s,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_neg,trace_add,trace_smul,trace_neg,smul_eq_mul,trace_mul_comm Y X]
  ring

theorem fourth_energy (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (contactDefect G d * contactDefect G d).trace -
      (commutator G (reflection G d) * commutator G (reflection G d)).trace / 4 =
      49 * (T d * T d).trace := by
  have p := impulse_symm x y u v
  have s : (commutator G (reflection G d))ᵀ = -commutator G (reflection G d) := by
    rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,
      TriangleForest.adjMatrix_transpose,(reflection_symm h p).eq,neg_sub]
  have z := field_norm h p (contact_signs h d).symm
  dsimp only at z
  rw [reflection_fields h,symmetric_skew_norm (defect_symm h p) s,impulse_contact_norm h q,
    impulse_contact_dot h q,impulse_score q] at z
  linarith

lemma defect_overlap (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (contactDefect G d * contactDefect G d).trace =
      49 * (T d * T d).trace - 796 + overlap G (reflection G d) (reflection G d) / 2 := by
  have t := fourth_energy h q
  rw [reflected_bracket h q] at t
  linarith

end Conway99.Correspondence
