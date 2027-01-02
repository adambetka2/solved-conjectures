module

public import Conway99.NortonMasks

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
local notation "M" => nortonMask G
local notation "L" => nortonSchur G
local notation "w" => nortonRow G

variable {t r s : ℚ}

lemma norton_mask_eigen (z : X *ᵥ 1 = 0) (p : X * R = r • X) (e : t * r = 7 * s)
    (i j : V) :
    X *ᵥ ((M t).col i * (M t).col j) = X *ᵥ w s i j := by
  have g : (R).col i + (R).col j = (R) *ᵥ (δ i + δ j) := by
    rw [Matrix.mulVec_add,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  rw [norton_mask_product,nortonRow,Matrix.mulVec_add,Matrix.mulVec_smul,z,
    smul_zero,add_zero,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_smul,g,Matrix.mulVec_mulVec,p,Matrix.smul_mulVec,smul_smul]
  rw [show t / 7 * r = s by linarith]

theorem norton_mask_row (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (t : ℚ) (i j : V) : L t X i j = F (B X) (w t i j) (w t i j) := by
  obtain ⟨c,d⟩ := norton_block_center h m
  obtain ⟨p,q⟩ := norton_block_frame h m
  have z := congrArg Matrix.transpose p
  rw [Matrix.transpose_mul,(show (R)ᵀ = R from pairCut_frame_symm),Matrix.transpose_smul] at z
  have l := norton_mask_eigen d z (show t * 7 = 7 * t by ring) i j
  have r := norton_mask_eigen c q (show -t * -7 = 7 * t by ring) i j
  rw [norton_schur,pairCutForm,r,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,l,
    Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec]
  rfl

theorem norton_mask_form (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (t : ℚ) (i j : V) : 2 * L t X i j = F X (w t i j) (w t i j) := by
  have e (a : V → ℚ) : F (B X)ᵀ a a = F (B X) a a := by
    rw [pairCutForm,Matrix.mulVec_transpose,dotProduct_comm,← Matrix.dotProduct_mulVec]
    rfl
  have g : F X (w t i j) (w t i j) =
      F (B X) (w t i j) (w t i j) + F (B X)ᵀ (w t i j) (w t i j) := by
    conv_lhs => rw [← norton_symmetrize m]
    rw [pairCutForm,Matrix.add_mulVec,dotProduct_add]
    rfl
  rw [norton_mask_row h m,g,e,two_mul]

omit [Fintype V] in
lemma norton_row_self (t : ℚ) (i : V) :
    w t i i = (4 : ℚ) • (A).col i + (1 + 2 * t) • δ i := by
  ext x
  by_cases a : x = i
  · subst x
    simp [nortonRow,pairCutFrame,_root_.SimpleGraph.adjMatrix_apply]
    ring
  by_cases e : G.Adj x i <;>
    norm_num [nortonRow,pairCutFrame,Matrix.one_apply,_root_.SimpleGraph.adjMatrix_apply,a,e]

lemma norton_row_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i j)
    (a : G.Adj i k) (b : G.Adj j k) (t : ℚ) :
    w t i j = (t + 2) • (δ i + δ j) + (4 : ℚ) • δ k := by
  rw [nortonRow,pairCut_product_edge h e a b]
  module

lemma norton_row_far (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) (t : ℚ) :
    w t i j = (4 : ℚ) • (δ u + δ v) + t • (δ i + δ j) := by
  rw [nortonRow,pairCut_product_far h q]

end Conway99.Correspondence
