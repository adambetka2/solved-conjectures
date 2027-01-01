module

public import Conway99.ResidueSections
public import Conway99.QuietPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

def pairCutFrame (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (1 : Matrix V V ℚ) + (2 : ℚ) • G.adjMatrix ℚ

def pairCutSide (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j : V) (x : V) : ℚ :=
  if x = i ∨ x = j then 0 else if G.Adj i x ↔ G.Adj j x then 1 else -1

def pairCutRest (i j : V) : V → ℚ := 1 - Pi.single i 1 - Pi.single j 1

def pairCutLeft (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j : V) (x : V) : ℚ :=
  if pairCutSide G i j x = -1 then 1 else 0

def pairCutRight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j : V) (x : V) : ℚ :=
  if pairCutSide G i j x = 1 then 1 else 0

def pairCutForm (X : Matrix V V ℚ) (a b : V → ℚ) : ℚ := a ⬝ᵥ X *ᵥ b

local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm

def pairCutOperator (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if i = j then 0 else
    F X (pairCutLeft G i j) (pairCutRight G i j) + if G.Adj i j then 6 * X i j else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,pairCutForm,Matrix.add_mulVec,dotProduct_add]
    split_ifs <;> ring
  map_smul' t X := by
    ext i j
    simp only [RingHom.id_apply,Matrix.smul_apply,Matrix.of_apply,pairCutForm,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    split_ifs <;> ring

local notation "Γ" => pairCutOperator G

omit [Fintype V] in
lemma pairCut_sides (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : i ≠ j) :
    pairCutRest i j = pairCutLeft G i j + pairCutRight G i j ∧
    pairCutSide G i j = pairCutRight G i j - pairCutLeft G i j := by
  have t (x : V) : pairCutRest i j x = pairCutLeft G i j x + pairCutRight G i j x ∧
      pairCutSide G i j x = pairCutRight G i j x - pairCutLeft G i j x := by
    by_cases e : x = i
    · subst x
      norm_num [pairCutRest,pairCutLeft,pairCutRight,pairCutSide,n,n.symm,Pi.single_apply]
    by_cases f : x = j
    · subst x
      norm_num [pairCutRest,pairCutLeft,pairCutRight,pairCutSide,n,n.symm,Pi.single_apply]
    by_cases a : G.Adj i x ↔ G.Adj j x <;>
      norm_num [pairCutRest,pairCutLeft,pairCutRight,pairCutSide,Pi.single_apply,e,f,a]
  exact ⟨funext fun x => (t x).1,funext fun x => (t x).2⟩

omit [DecidableEq V] in
lemma pairCut_symm (s : X.IsSymm) (a b : V → ℚ) : F X a b = F X b a := by
  unfold pairCutForm
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,s.eq,dotProduct_comm]

omit [DecidableEq V] in
lemma pairCut_split (X : Matrix V V ℚ) (a b c d : V → ℚ) :
    F X (a + b) (c + d) = F X a c + F X a d + F X b c + F X b d := by
  simp only [pairCutForm,Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  ring

lemma pairCut_difference (s : X.IsSymm) (n : i ≠ j) :
    4 * (Γ X i j - if G.Adj i j then 6 * X i j else 0) =
    F X (pairCutRest i j) (pairCutRest i j) -
    F X (pairCutSide G i j) (pairCutSide G i j) := by
  obtain ⟨p,q⟩ := pairCut_sides G n
  let l := pairCutLeft G i j
  let r := pairCutRight G i j
  change 4 * ((if i = j then 0 else F X l r + if G.Adj i j then 6 * X i j else 0) - _) = _
  rw [ite_eq_right n,add_sub_cancel_right,p,q,pairCut_split]
  have z : F X (r-l) (r-l) = F X r r - F X r l - F X l r + F X l l := by
    simp only [pairCutForm,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub]
    ring
  rw [z,pairCut_symm s r l]
  unfold l r
  ring

lemma pairCut_basis (X : Matrix V V ℚ) (i j : V) :
    F X (δ i) (δ j) = X i j := by
  simp [pairCutForm,single_dotProduct]

lemma pairCut_unit (X : Matrix V V ℚ) (i : V) (a : V → ℚ) :
    F X (δ i) a = (X *ᵥ a) i := by
  simp [pairCutForm,single_dotProduct]

lemma pairCut_rest (s : X.IsSymm) (z : ∀ i, X i i = 0) (t : X *ᵥ 1 = 0) (i j : V) :
    F X (pairCutRest i j) (pairCutRest i j) = 2 * X i j := by
  have t' : (1 : V → ℚ) ᵥ* X = 0 := by rw [← Matrix.mulVec_transpose,s.eq,t]
  have g (a : V → ℚ) : (1 : V → ℚ) ⬝ᵥ X *ᵥ a = 0 := by
    rw [Matrix.dotProduct_mulVec,t',zero_dotProduct]
  have w (i : V) : (1 : V → ℚ) ⬝ᵥ X.col i = 0 := by
    rw [← Matrix.mulVec_single_one,g]
  simp only [pairCutRest,pairCutForm,sub_dotProduct,w,Matrix.mulVec_sub,t,
    dotProduct_sub,dotProduct_zero,Matrix.mulVec_single_one,single_dotProduct,
    Matrix.col_apply,z,s.apply i j]
  ring

end Conway99.Correspondence
