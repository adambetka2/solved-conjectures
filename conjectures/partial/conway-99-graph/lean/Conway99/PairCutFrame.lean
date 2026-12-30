module

public import Conway99.PairCutForms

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

structure PairCutLocal (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (X : Matrix V V ℚ) : Prop where
  symm : X.IsSymm
  diag : ∀ i, X i i = 0
  centered : X *ᵥ 1 = 0
  near : ∀ ⦃i j⦄, i = j ∨ G.Adj i j → (X * pairCutFrame G) i j = 0
  triangle : ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → G.Adj j k → X i j + X j k + X k i = 0

def pairCutSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | PairCutLocal G X}
  zero_mem' := by
    refine ⟨Matrix.isSymm_zero,fun _ => rfl,Matrix.zero_mulVec _,?_,?_⟩
    · intros
      rw [Matrix.zero_mul,Matrix.zero_apply]
    intros
    simp
  add_mem' := by
    intro X Y (p : PairCutLocal G X) (q : PairCutLocal G Y)
    refine ⟨p.symm.add q.symm,?_,?_,?_,?_⟩
    · intro i
      rw [Matrix.add_apply,p.diag,q.diag,zero_add]
    · rw [Matrix.add_mulVec,p.centered,q.centered,zero_add]
    · intro i j e
      rw [Matrix.add_mul,Matrix.add_apply,p.near e,q.near e,zero_add]
    intro i j k e f g
    simp only [Matrix.add_apply]
    linarith [p.triangle e f g,q.triangle e f g]
  smul_mem' := by
    intro r X (p : PairCutLocal G X)
    refine ⟨p.symm.smul r,?_,?_,?_,?_⟩
    · intro i
      rw [Matrix.smul_apply,p.diag,smul_zero]
    · rw [Matrix.smul_mulVec,p.centered,smul_zero]
    · intro i j e
      rw [Matrix.smul_mul,Matrix.smul_apply,p.near e,smul_zero]
    intro i j k e f g
    rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,← smul_add,← smul_add,
      p.triangle e f g,smul_zero]

omit [Fintype V] in
lemma pairCut_frame_symm :
    (R).IsSymm := by
  ext i j
  simp [pairCutFrame,Matrix.one_apply,_root_.SimpleGraph.adjMatrix_apply,G.adj_comm,eq_comm]

lemma pairCut_frame_swap (s : X.IsSymm) (i j : V) :
    (R * X) i j = (X * R) j i := by
  exact congrArg (fun M => M j i) (show (R * X)ᵀ = X * R by
    rw [Matrix.transpose_mul,s.eq,(pairCut_frame_symm (G := G)).eq])

lemma pairCut_square (h : G.IsSRGWith 99 14 1 2) :
    R * R = (49 : ℚ) • (1 : Matrix V V ℚ) + (8 : ℚ) • J := by
  unfold pairCutFrame
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_smul,adjMatrix_sq_rat h]
  module

lemma pairCut_shift (X : Matrix V V ℚ) :
    R * X + X * R = (2 : ℚ) • shift G X := by
  rw [shift_apply]
  unfold pairCutFrame
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_smul]
  module

lemma pairCut_bracket (X : Matrix V V ℚ) :
    R * X - X * R = (2 : ℚ) • commutator G X := by
  rw [commutator_apply]
  unfold pairCutFrame
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_smul]
  module

omit [DecidableEq V] in
lemma pairCut_center (X : Matrix V V ℚ) : X *ᵥ 1 = 0 ↔ X * J = 0 := by
  constructor
  · intro a
    ext i j
    simpa [TriangleForest.onesMatrix,Matrix.mul_apply,Matrix.mulVec,dotProduct] using congrFun a i
  intro a
  ext i
  simpa [TriangleForest.onesMatrix,Matrix.mul_apply,Matrix.mulVec,dotProduct] using
    congrArg (fun M => M i i) a

lemma PairCutLocal.left (p : PairCutLocal G X) : J * X = 0 := by
  have t := congrArg Matrix.transpose ((pairCut_center X).mp p.centered)
  rw [Matrix.transpose_mul,p.symm.eq,Matrix.transpose_zero] at t
  exact t

lemma pairCut_frame_twice (h : G.IsSRGWith 99 14 1 2) (t : X *ᵥ 1 = 0) :
    X * R * R = (49 : ℚ) • X := by
  rw [Matrix.mul_assoc,pairCut_square h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,(pairCut_center _).mp t,smul_zero,add_zero]

lemma pairCut_frame_diagonal (p : PairCutLocal G X) (i : V) : (R * X * R) i i = 0 := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : j = i ∨ G.Adj j i
  · rw [p.near e,mul_zero]
  have z := not_or.mp e
  have m : ¬ G.Adj i j := fun t => z.2 t.symm
  simp [pairCutFrame,Ne.symm z.1,_root_.SimpleGraph.adjMatrix_apply,m]

lemma pairCut_form_column (X : Matrix V V ℚ) (i j : V) :
    F X (δ i) ((R).col j) = (X * R) i j := by
  rw [pairCut_unit]
  rfl

lemma pairCut_form_frame (X : Matrix V V ℚ) (i j : V) :
    F X ((R).col i) ((R).col j) = (R * X * R) i j := by
  rw [Matrix.mul_assoc]
  have v : (R).col i = (R).row i := funext fun k => (pairCut_frame_symm (G := G)).apply i k
  rw [v]
  rfl

omit [Fintype V] in
lemma pairCut_side_formula (i j : V) :
    pairCutSide G i j = (R).col i * (R).col j - ((R).col i + (R).col j) + 1 := by
  ext x
  by_cases m : x = i
  · subst x
    simp [pairCutSide,pairCutFrame,Matrix.one_apply,_root_.SimpleGraph.adjMatrix_apply]
  by_cases n : x = j
  · subst x
    simp [pairCutSide,pairCutFrame,_root_.SimpleGraph.adjMatrix_apply,m]
  by_cases e : G.Adj i x <;> by_cases f : G.Adj j x <;>
    norm_num [pairCutSide,pairCutFrame,Matrix.one_apply,_root_.SimpleGraph.adjMatrix_apply,
      m,n,e,f,G.adj_comm x i,G.adj_comm x j]

end Conway99.Correspondence
