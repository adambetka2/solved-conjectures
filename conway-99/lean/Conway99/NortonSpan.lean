module

public import Conway99.NortonTables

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

def nortonSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :
    Submodule ℚ (Matrix V V ℚ) :=
  Submodule.span ℚ {Y | ∃ a b : V → ℚ,
    (G.adjMatrix ℚ) *ᵥ a = (3 : ℚ) • a ∧
    (G.adjMatrix ℚ) *ᵥ b = (-4 : ℚ) • b ∧
    Matrix.hadamard (nortonTable G t a) (nortonTable G (-t) b) = Y}

lemma norton_block_project (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) :
    B X * projF G = B X := by
  have z := (pairCut_center _).mp (norton_block_center h m).1
  rw [projF,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_smul,z,norton_right h m]
  module

lemma norton_tensor_sum (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) :
    ∑ i, nortonTensor ((B X).col i) ((projF G).col i) = X := by
  have s (i j : V) :
      ∑ k, B X i k * projF G j k = B X i j := by
    change (B X * (projF G)ᵀ) i j = _
    rw [projF_transpose,norton_block_project h m]
  ext i j
  simp only [Matrix.sum_apply,nortonTensor,Matrix.add_apply,vecMulVec_apply,
    Matrix.col_apply,sum_add_distrib]
  rw [s]
  have z : (∑ k, projF G i k * B X j k) = B X j i := by
    simpa only [mul_comm] using s j i
  rw [z,norton_entry m]

theorem norton_span_eq (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    nortonSpan G t = (mixed G).map (L t) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,b,p,q,rfl⟩
    exact ⟨_,norton_tensor_mem p q,norton_tensor_product p q t⟩
  rintro _ ⟨X,m,rfl⟩
  rw [← norton_tensor_sum h m,map_sum]
  apply Submodule.sum_mem
  intro i _
  have g : (A) *ᵥ ((B X).col i) = (3 : ℚ) • (B X).col i := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,norton_left h m,
      Matrix.smul_mulVec]
  have k : (A) *ᵥ ((projF G).col i) = (-4 : ℚ) • (projF G).col i := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,adjMatrix_mul_projF h,
      Matrix.smul_mulVec]
  exact Submodule.subset_span ⟨_,_,g,k,(norton_tensor_product g k t).symm⟩

theorem norton_span_rank (h : G.IsSRGWith 99 14 1 2) (q : t ^ 2 = 16) :
    finrank ℚ (nortonSpan G t) + finrank ℚ (squareSpace G) = 2376 := by
  rw [norton_span_eq h,norton_schur_rank h q,norton_rank h]

theorem norton_span_full (h : G.IsSRGWith 99 14 1 2) (a : NortonRegular t)
    (q : t ^ 2 ≠ 16) :
    finrank ℚ (nortonSpan G t) = 2376 := by
  rw [norton_span_eq h,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (norton_schur_injective h a q),mixed_dimension h]

end Conway99.Correspondence
