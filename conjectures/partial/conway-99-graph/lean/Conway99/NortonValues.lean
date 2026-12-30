module

public import Conway99.NortonProducts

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
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "H" => pairCutPair
local notation "Z₀" => pairCutProbe G

local notation "B" => nortonBlock G
local notation "U" => nortonProduct G
local notation "D" => nortonJoint G

lemma norton_entry (m : X ∈ mixed G) (i j : V) :
    B X i j + B X j i = X i j :=
  congrArg (fun M => M i j) (norton_symmetrize m)

lemma norton_diagonal (m : X ∈ mixed G) (i : V) :
    2 * B X i i = X i i := by
  rw [two_mul,norton_entry m]

lemma norton_pair (m : X ∈ mixed G) (d : ∀ i, X i i = 0) (i j : V) :
    F (B X) (δ i + δ j) (δ i + δ j) = X i j := by
  simp only [pairCut_split,pairCut_basis]
  linarith [norton_diagonal m i,norton_diagonal m j,norton_entry m i j,d i,d j]

lemma norton_self_left (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (i : V) (b : V → ℚ) : F (B X) (U 4 i i) b = 19 * F (B X) (δ i) b := by
  have v : (A).col i = (A).row i := funext fun k =>
    (show (A).IsSymm from TriangleForest.adjMatrix_transpose).apply i k
  have e : F (B X) ((A).col i) b = F (A * B X) (δ i) b := by
    rw [v,pairCut_unit,← Matrix.mulVec_mulVec]
    rfl
  rw [norton_product_self]
  have u := norton_left h m
  rw [u] at e
  simp only [pairCutForm,Matrix.smul_mulVec,dotProduct_smul,add_dotProduct,smul_dotProduct,
    smul_eq_mul] at e ⊢
  linarith

lemma norton_self_right (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (i : V) : F (B X) (δ i) (U (-3) i i) = 5 * B X i i := by
  have e : (B X *ᵥ (A).col i) i = (-4 : ℚ) * B X i i :=
    congrArg (fun M => M i i) (norton_right h m)
  rw [norton_product_self,pairCut_unit,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_single_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
  change -4 * B X i i + (-3 : ℚ) ^ 2 * B X i i = _
  ring

theorem norton_joint_diagonal (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (i : V) : 2 * D X i i = 99 * X i i := by
  rw [norton_joint,norton_self_left h m,norton_self_right h m]
  simp only [pairCut_split,pairCut_basis]
  linarith [norton_diagonal m i]

theorem norton_joint_far (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (d : ∀ i, X i i = 0) (q : circuit G i u j v) :
    D X i j = X i j + X u v := by
  rw [norton_joint,norton_product_far h 4 q,norton_product_far h (-3) q,norton_pair m d,
    norton_pair m d]

end Conway99.Correspondence
