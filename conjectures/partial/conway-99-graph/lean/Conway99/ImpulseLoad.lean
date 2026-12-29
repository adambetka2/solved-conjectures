module

public import Conway99.CubicRank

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
lemma symmetric_load (s : X.IsSymm) (i j : V) :
    (J * X) i j = loads V X j := by
  rw [← loads_ones X j i, ← Matrix.transpose_apply (J * X), Matrix.transpose_mul, s.eq,
    onesMatrix_transpose]

omit [DecidableEq V] in
lemma load_trace (p : X.IsSymm) (Y : Matrix V V ℚ) :
    (X * (Y * J)).trace = loads V X ⬝ᵥ loads V Y := by
  rw [trace_mul_cycle',← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := J * X), symmetric_load p]
  rw [sum_comm]
  simp only [← mul_sum, ← loads_apply, dotProduct]

lemma impulse_signs (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    Opposed G d := by
  rw [← impulse_projection h q]
  exact (signs G).smul_mem _ ((sign_proj h).map_mem _)

omit [DecidableRel G.Adj] in
lemma trace_impulse (p : Opposed G X) (q : circuit G x u y v) :
    (d * X).trace = 4 * X x y := by
  rw [impulse, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_sub,
    trace_add, trace_single_mul, trace_single_mul, trace_single_mul, trace_single_mul,
    p.symm.apply x y, p.symm.apply u v, p.square q]
  simp only [one_smul]
  ring

omit [Fintype V] [DecidableRel G.Adj] in
lemma impulse_value (q : circuit G x u y v) : d x y = 1 := by
  simp [impulse, q.1.symm,q.2.2.1.ne.symm,q.2.2.2.2.2.ne]

lemma impulse_load :
    loads V d = Pi.single x 1 + Pi.single y 1 - Pi.single u 1 - Pi.single v 1 := by
  have t (i j : V) : loads V (Matrix.single i j 1) = Pi.single i 1 := by
    change Matrix.single i j 1 *ᵥ (1 : V → ℚ) = _
    rw [Matrix.single_mulVec,Pi.one_apply,one_mul]
    rfl
  simp only [impulse,map_add,map_sub,t]

lemma impulse_total : J *ᵥ loads V d = 0 := by
  rw [impulse_load]
  simp only [mulVec_add,mulVec_sub,mulVec_single_one]
  ext i
  simp [onesMatrix]

omit [DecidableRel G.Adj] in
lemma impulse_score (q : circuit G x u y v) :
    loads V d ⬝ᵥ loads V d = 4 := by
  rw [impulse_load]
  simp only [sub_dotProduct,add_dotProduct,single_dotProduct,one_mul,Pi.sub_apply,Pi.add_apply,
    Pi.single_apply,q.1,q.1.symm,q.2.1,q.2.1.symm,q.2.2.1.ne,q.2.2.1.ne.symm,q.2.2.2.1.ne,
    q.2.2.2.1.ne.symm,q.2.2.2.2.1.ne,q.2.2.2.2.1.ne.symm,q.2.2.2.2.2.ne,q.2.2.2.2.2.ne.symm,
    ↓reduceIte]
  norm_num

lemma impulse_adjacent (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    loads V d ⬝ᵥ A *ᵥ loads V d = -8 := by
  rw [impulse_load]
  simp only [sub_dotProduct,add_dotProduct,single_dotProduct,one_mul,mulVec_add,mulVec_sub,
    mulVec_single_one,Pi.sub_apply,Pi.add_apply,Matrix.col_apply,_root_.SimpleGraph.adjMatrix_apply,
    q.missing h,q.rot.missing h,q.rot.rot.missing h,q.rot.rot.rot.missing h,
    q.2.2.1,q.2.2.1.symm,q.2.2.2.1,q.2.2.2.1.symm,q.2.2.2.2.1,q.2.2.2.2.1.symm,
    q.2.2.2.2.2,q.2.2.2.2.2.symm,↓reduceIte]
  norm_num

lemma impulse_second (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    A *ᵥ loads V d ⬝ᵥ A *ᵥ loads V d = 56 := by
  rw [dotProduct_mulVec,← mulVec_transpose,TriangleForest.adjMatrix_transpose,mulVec_mulVec,
    adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,impulse_total,
    smul_zero,add_zero,sub_dotProduct,smul_dotProduct,smul_eq_mul,impulse_score q,dotProduct_comm,
    impulse_adjacent h q]
  norm_num

lemma contact_load (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    loads V (T X) = H (loads V X) := by
  funext i
  have a := contact_adjoint h (B (Pi.single i 1)) X
  have b : T (B (Pi.single i 1)) = B (H (Pi.single i 1)) :=
    LinearMap.congr_fun (contact_potential h) _
  rw [b,potential_pair h p, potential_pair h (contact_signs h X)] at a
  let K := (7 : ℚ) • (1 : Matrix V V ℚ) - (1/2 : ℚ) • A
  have e : Kᵀ = K := by
    simp only [K,transpose_sub,transpose_smul,transpose_one,TriangleForest.adjMatrix_transpose]
  change -4 * (K *ᵥ Pi.single i 1 ⬝ᵥ loads V X) = _ at a
  rw [dotProduct_comm, dotProduct_mulVec,← mulVec_transpose,e,dotProduct_comm,
    single_dotProduct,single_dotProduct, one_mul,one_mul] at a
  change loads V _ i = (K *ᵥ loads V X) i
  linarith

lemma impulse_contact_load (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    loads V (T d) = (7 : ℚ) • loads V d - (1/2 : ℚ) • A *ᵥ loads V d := by
  rw [contact_load h (impulse_signs h q),halfLaplacian,mulVecLin_apply,sub_mulVec,
    smul_mulVec,one_mulVec,smul_mulVec]

lemma impulse_contact_dot (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    loads V d ⬝ᵥ loads V (T d) = 32 := by
  rw [impulse_contact_load h q,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,impulse_score q,impulse_adjacent h q]
  norm_num

lemma impulse_contact_norm (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    loads V (T d) ⬝ᵥ loads V (T d) = 266 := by
  rw [impulse_contact_load h q]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (A *ᵥ loads V d) (loads V d),impulse_score q,impulse_adjacent h q,
    impulse_second h q]
  norm_num

omit [DecidableEq V] in
lemma shift_load (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    loads V (L X) = A *ᵥ loads V X + (15 : ℚ) • loads V X := by
  have f : loads V (X * A) = (14 : ℚ) • loads V X := by
    funext i
    rw [← loads_ones _ i i,Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_apply,
      loads_ones,Pi.smul_apply]
  rw [shift_apply, map_add,map_add,f,loads_mul]
  module

def reflection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  shift G - (2 : ℚ) • contact G

lemma reflection_apply (X : Matrix V V ℚ) : reflection G X = L X - (2 : ℚ) • T X := rfl

lemma reflected_load (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    loads V (reflection G d) ⬝ᵥ loads V (reflection G d) = 196 := by
  have t : loads V (reflection G d) = loads V d + (2 : ℚ) • A *ᵥ loads V d := by
    rw [reflection_apply,map_sub,map_smul,shift_load h,impulse_contact_load h q]
    module
  rw [t]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (A *ᵥ loads V d) (loads V d),impulse_score q,impulse_adjacent h q,
    impulse_second h q]
  norm_num

end Conway99.Correspondence
