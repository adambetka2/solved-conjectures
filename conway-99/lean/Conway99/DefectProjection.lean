module

public import Conway99.FourthEnergy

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

lemma row_inverse_right (h : G.IsSRGWith 99 14 1 2) :
    A * rowInverse G - (11 : ℚ) • rowInverse G = 1 := by
  have t := congrArg transpose (row_inverse h)
  have f : (rowInverse G)ᵀ = rowInverse G := by
    simp only [rowInverse, transpose_sub, transpose_smul, projOne_transpose,
      projE_transpose, projF_transpose]
  rwa [transpose_sub,transpose_mul,transpose_smul,transpose_one,f,
    TriangleForest.adjMatrix_transpose] at t

lemma load_lift (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    A *ᵥ liftLoad G X - (11 : ℚ) • liftLoad G X = loads V X := by
  rw [liftLoad_apply h p,mulVec_mulVec,← smul_mulVec,← sub_mulVec,row_inverse_right h,one_mulVec]

lemma contact_twice (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    T (T X) = U (U X) + B (H (liftLoad G X)) := by
  have f : T X = U X + B (liftLoad G X) := (sub_add_cancel _ _).symm
  have t : T (B (liftLoad G X)) = B (H (liftLoad G X)) :=
    LinearMap.congr_fun (contact_potential h) _
  have e : T (U X) = U (U X) := by
    rw [reduced_centered h (reduced_signs h X) (reduced_center h p),contact_apply,
      (sign_proj h).map_id _ (reduced_signs h X)]
  rw [f,map_add,t,e]

lemma vertex_projection (p : Opposed G X) :
    P (X * J + J * X) = (-1/2 : ℚ) • B (loads V X) := by
  have t : X * J + J * X = endpoints V (loads V X) := by
    ext i j
    rw [Matrix.add_apply,symmetric_load p.symm,loads_ones]
    rfl
  rw [t,potential_apply,smul_smul]
  norm_num

lemma defect_projection (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    P (contactDefect G X) = U (U X) + (3/2 : ℚ) • B (liftLoad G X) := by
  have t : P (L (T X)) = T (T X) := by
    conv_rhs => rw [contact_apply, (sign_proj h).map_id _ (contact_signs h X)]
  have l : H (liftLoad G X) - (-1/2 : ℚ) • loads V X = (3/2 : ℚ) • liftLoad G X := by
    rw [halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    have r := load_lift h p
    have e : A *ᵥ liftLoad G X = loads V X + (11 : ℚ) • liftLoad G X :=
      (sub_eq_iff_eq_add).mp r
    rw [e]
    module
  rw [contact_defect_apply,map_sub,t,contact_twice h p,vertex_projection p,add_sub_assoc,
    ← map_smul,← map_sub,l,map_smul]

lemma potential_orthogonal (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (f : V → ℚ) :
    (B f * U X).trace = 0 := by
  rw [potential_pair h (reduced_signs h X),reduced_center h p,dotProduct_zero,mul_zero]

lemma layer_norm (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    (B (liftLoad G X) * B (liftLoad G X)).trace =
      (T X * T X).trace - (U X * U X).trace := by
  have z : T X = U X + B (liftLoad G X) := (sub_add_cancel _ _).symm
  rw [z,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
    trace_mul_comm (U X) (B _),potential_orthogonal h p]
  ring

lemma defect_projected_norm (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    (P (contactDefect G X) * P (contactDefect G X)).trace =
      (U (U X) * U (U X)).trace + 9/4 * ((T X * T X).trace - (U X * U X).trace) := by
  rw [defect_projection h p,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_add,trace_smul,trace_smul,trace_add,trace_smul,
    trace_mul_comm (U (U X)) (B _),potential_orthogonal h (reduced_signs h X), layer_norm h p]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq V] in
lemma edge_square_load (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    (∑ i, ∑ j, if G.Adj i j then (f i + f j)^2 else 0) =
      28 * (f ⬝ᵥ f) + 2 * (f ⬝ᵥ A *ᵥ f) := by
  have t : (∑ i, ∑ j, if G.Adj i j then f i ^ 2 else 0) = 14 * (f ⬝ᵥ f) := by
    have l (i : V) : G.degree i = 14 := h.regular i
    simp only [← sum_filter, ← _root_.SimpleGraph.neighborFinset_eq_filter,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,l,nsmul_eq_mul,← mul_sum,
      dotProduct,sq]
    norm_num
  have s : (∑ i, ∑ j, if G.Adj i j then f j ^ 2 else 0) = 14 * (f ⬝ᵥ f) := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) t
    exact if_congr (G.adj_comm _ _) rfl rfl
  have e : (∑ i, ∑ j, if G.Adj i j then f i * f j else 0) = f ⬝ᵥ A *ᵥ f := by
    simp only [← sum_filter,← _root_.SimpleGraph.neighborFinset_eq_filter,← mul_sum,dotProduct,
      _root_.SimpleGraph.adjMatrix_mulVec_apply]
  have g (i j : V) : (if G.Adj i j then (f i + f j)^2 else 0) =
      (if G.Adj i j then f i ^ 2 else 0) + (if G.Adj i j then f j ^ 2 else 0) +
      2 * (if G.Adj i j then f i * f j else 0) := by
    split <;> ring
  simp only [g,sum_add_distrib,← mul_sum,t,s,e]
  ring

lemma close_floor (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (s : X.IsSymm) (f : ∀ i, X i i = -(loads V d i + loads V d i))
    (g : ∀ ⦃i j⦄, G.Adj i j → X i j = -(loads V d i + loads V d j)) :
    112 ≤ (X * X).trace := by
  have t (i j : V) :
      (if i = j then 4 * (loads V d i * loads V d i) else 0) +
      (if G.Adj i j then (loads V d i + loads V d j)^2 else 0) ≤ (X i j)^2 := by
    by_cases b : i = j
    · subst j
      simp only [ite_true,ite_eq_right (show ¬ G.Adj i i by simp),add_zero,f]
      exact le_of_eq (by ring)
    rw [ite_eq_right b,zero_add]
    split
    next a => rw [g a,neg_sq]
    exact sq_nonneg _
  have l := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => t i j))
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, edge_square_load h,
    impulse_adjacent h q, impulse_score q] at l
  have e := trace_squares X
  rw [s.eq] at e
  rw [e]
  change 4 * (loads V d ⬝ᵥ loads V d) + (28 * 4 + 2 * -8) ≤ _ at l
  rw [impulse_score q] at l
  linarith

lemma defect_close (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (P (contactDefect G d) * P (contactDefect G d)).trace + 112 ≤
      (contactDefect G d * contactDefect G d).trace := by
  let R := contactDefect G d
  have p : Opposed G (P R) := (sign_proj h).map_mem _
  have s := impulse_symm x y u v
  have z := contact_signs h d
  have a : (R - P R).IsSymm := (defect_symm h s).sub p.symm
  have t := close_floor h q a
    (fun i => by
      rw [Matrix.sub_apply,p.diag,sub_zero]
      unfold R
      rw [contact_defect_apply,Matrix.sub_apply,z.shift_diag,Matrix.add_apply,symmetric_load s,
        loads_ones,zero_sub])
    (fun i j e => by
      rw [Matrix.sub_apply,p.edge e,sub_zero]
      unfold R
      rw [contact_defect_apply,Matrix.sub_apply,z.shift_edge h e,Matrix.add_apply,symmetric_load s,
        loads_ones,zero_sub])
  have b := sign_test h p R
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
    trace_mul_comm (P R) R,b] at t
  change (P R * P R).trace + 112 ≤ (R * R).trace
  linarith

end Conway99.Correspondence
