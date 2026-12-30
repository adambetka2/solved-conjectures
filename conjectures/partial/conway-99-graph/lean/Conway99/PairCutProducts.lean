module

public import Conway99.PairCutFrame

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G

lemma pairCut_factor (n : i ≠ j) (x : V) :
    ((R).col i * (R).col j) x =
      (if G.Adj i j then (2 : ℚ) * (δ i x + δ j x) else 0) +
      (if x ∈ Diagonal.common G i j then 4 else 0) := by
  by_cases a : x = i
  · subst x
    by_cases e : G.Adj i j <;>
      norm_num [pairCutFrame,Matrix.one_apply,n,Pi.single_apply,Diagonal.mem_common,
        _root_.SimpleGraph.adjMatrix_apply,e]
  by_cases b : x = j
  · subst x
    by_cases e : G.Adj i j <;>
      norm_num [pairCutFrame,Matrix.one_apply,n.symm,Pi.single_apply,Diagonal.mem_common,
        _root_.SimpleGraph.adjMatrix_apply,e,G.adj_comm j i]
  by_cases e : G.Adj i x <;> by_cases f : G.Adj j x <;>
    norm_num [pairCutFrame,Matrix.one_apply,Pi.single_apply,Diagonal.mem_common,
      _root_.SimpleGraph.adjMatrix_apply,a,b,e,f,G.adj_comm x i,G.adj_comm x j]

lemma pairCut_product_far (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) :
    (R).col i * (R).col j = (4 : ℚ) • (δ u + δ v) := by
  ext x
  rw [pairCut_factor q.1,ite_eq_right (q.missing h),zero_add,q.parents h]
  by_cases a : x = u
  · subst x
    norm_num [Pi.single_apply,q.2.1]
  by_cases b : x = v <;> norm_num [a,b,Pi.single_apply,q.2.1.symm]

lemma pairCut_product_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j)
    (a : G.Adj i k) (b : G.Adj j k) :
    (R).col i * (R).col j = (2 : ℚ) • (δ i + δ j) + (4 : ℚ) • δ k := by
  ext x
  rw [pairCut_factor e.ne,ite_eq_left e,triangle_common h e a b]
  by_cases c : x = k <;> simp [Pi.single_apply,c,mul_add]

omit [DecidableEq V] in
lemma pairCut_form_cancel (s : X.IsSymm) (t : X *ᵥ 1 = 0)
    (a b : V → ℚ) (z : F X a b = 0) :
    F X (a - b + 1) (a - b + 1) = F X a a + F X b b := by
  have g : F X b a = 0 := (pairCut_symm s b a).trans z
  have f (v : V → ℚ) : F X v 1 = 0 := by
    rw [pairCutForm,t,dotProduct_zero]
  have u : F X (a-b) (a-b) = F X a a + F X b b := by
    unfold pairCutForm at *
    simp only [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,z,g]
    ring
  rw [pairCut_split,u,pairCut_symm s 1 (a-b),f,f,add_zero,add_zero,add_zero]

lemma pairCut_product_vanish (p : PairCutLocal G X) (i j : V) :
    F X ((R).col i * (R).col j) ((R).col i) = 0 := by
  have t : X *ᵥ (R).col i = (X * R).col i := rfl
  rw [pairCutForm,t,dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  by_cases a : k = i ∨ G.Adj k i
  · rw [Matrix.col_apply,p.near a,mul_zero]
  have z := not_or.mp a
  simp [pairCutFrame,Matrix.one_apply,z.1,_root_.SimpleGraph.adjMatrix_apply,z.2]

lemma pairCut_frame_sum (p : PairCutLocal G X) (i j : V) :
    F X ((R).col i + (R).col j) ((R).col i + (R).col j) = 2 * (R * X * R) i j := by
  rw [pairCut_split,pairCut_symm p.symm ((R).col j) ((R).col i),
    pairCut_form_frame,pairCut_form_frame,pairCut_form_frame,
    pairCut_frame_diagonal p,pairCut_frame_diagonal p]
  ring

lemma pairCut_eval (p : PairCutLocal G X) (n : i ≠ j) :
    4 * (Γ X i j - if G.Adj i j then 6 * X i j else 0) =
      2 * X i j - (F X ((R).col i * (R).col j) ((R).col i * (R).col j) +
      2 * (R * X * R) i j) := by
  have t : F X ((R).col i * (R).col j) ((R).col i + (R).col j) = 0 := by
    have d : F X ((R).col i * (R).col j) ((R).col j) = 0 := by
      rw [mul_comm]
      exact pairCut_product_vanish p _ _
    have c := pairCut_product_vanish p i j
    unfold pairCutForm at *
    rw [Matrix.mulVec_add,dotProduct_add,c,d,zero_add]
  rw [pairCut_difference p.symm n,pairCut_rest p.symm p.diag p.centered,
    pairCut_side_formula,pairCut_form_cancel p.symm p.centered _ _ t,pairCut_frame_sum p]

omit [DecidableEq V] in
lemma pairCut_polar (X : Matrix V V ℚ) (r s : ℚ) (a b : V → ℚ) :
    F X (r • a) (s • b) = r * s * F X a b := by
  rw [pairCutForm,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul,pairCutForm]
  ring

lemma pairCut_two (p : PairCutLocal G X) (i j : V) :
    F X (δ i + δ j) (δ i + δ j) = 2 * X i j := by
  rw [pairCut_split,pairCut_basis,pairCut_basis,pairCut_basis,pairCut_basis,
    p.diag,p.diag,p.symm.apply i j]
  ring

theorem pairCut_far (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X)
    (q : circuit G i u j v) :
    2 * Γ X i j = X i j - 16 * X u v - (R * X * R) i j := by
  have d := pairCut_eval p q.1
  rw [ite_eq_right (q.missing h),pairCut_product_far h q,pairCut_polar,pairCut_two p] at d
  linarith

theorem pairCut_edge (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X) (e : G.Adj i j) :
    2 * Γ X i j = 17 * X i j - (R * X * R) i j := by
  obtain ⟨k,w⟩ := Finset.card_eq_one.mp (Diagonal.one h e)
  obtain ⟨a,b⟩ := Diagonal.mem_common.mp (show k ∈ Diagonal.common G i j by rw [w]; simp)
  have d := pairCut_eval p e.ne
  rw [ite_eq_left e,pairCut_product_edge h e a b,pairCut_split,
    pairCut_polar,pairCut_polar,pairCut_polar,pairCut_polar,pairCut_basis,
    p.diag,pairCut_two p,pairCut_symm p.symm (δ k) (δ i + δ j)] at d
  have c : F X (δ i + δ j) (δ k) = X k i + X j k := by
    unfold pairCutForm
    rw [add_dotProduct,Matrix.mulVec_single_one,single_dotProduct,single_dotProduct,
      Matrix.col_apply,Matrix.col_apply,one_mul,one_mul,p.symm.apply]
  rw [c] at d
  linarith [p.triangle e a b]

end Conway99.Correspondence
