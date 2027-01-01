module

public import Conway99.NortonSpan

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

lemma norton_frame_ones (h : G.IsSRGWith 99 14 1 2) :
    R * J = (29 : ℚ) • J ∧ J * R = (29 : ℚ) • J := by
  have p : R * J = (29 : ℚ) • J := by
    rw [pairCutFrame,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,TriangleForest.adjMatrix_mul_ones h]
    module
  refine ⟨p,?_⟩
  have e := congrArg Matrix.transpose p
  rwa [Matrix.transpose_mul,(show (R)ᵀ = R from pairCut_frame_symm),onesMatrix_transpose,
    Matrix.transpose_smul,onesMatrix_transpose] at e

theorem norton_mask_pair (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    M t * M (-t) = (49 : ℚ) • (1 : Matrix V V ℚ) +
      (8 - 99 * t ^ 2 / 49) • J := by
  obtain ⟨a,b⟩ := norton_frame_ones h
  rw [nortonMask,nortonMask,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,a,b,TriangleForest.ones_mul_ones h,
    pairCut_square h]
  module

lemma norton_mask_cross (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) (t : ℚ) :
    M t * B X * M (-t) = (-49 : ℚ) • B X := by
  obtain ⟨a,b⟩ := norton_block_frame h m
  have c := (pairCut_center _).mp (norton_block_center h m).1
  have d := congrArg Matrix.transpose ((pairCut_center _).mp (norton_block_center h m).2)
  rw [Matrix.transpose_mul,onesMatrix_transpose,Matrix.transpose_transpose,
    Matrix.transpose_zero] at d
  rw [nortonMask,nortonMask,Matrix.add_mul,Matrix.smul_mul,d,smul_zero,
    add_zero,a,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,c,b,smul_zero,add_zero]
  module

omit [Fintype V] in
lemma norton_mask_diagonal (t : ℚ) (i j : V) :
    M t i j * M (-t) i j =
      (if i = j then 1 else 0) + 4 * (A) i j - t ^ 2 / 49 := by
  by_cases n : i = j
  · subst j
    simp [nortonMask,pairCutFrame,TriangleForest.onesMatrix,_root_.SimpleGraph.adjMatrix_apply]
    ring
  by_cases a : G.Adj i j <;>
    simp [nortonMask,pairCutFrame,TriangleForest.onesMatrix,_root_.SimpleGraph.adjMatrix_apply,
      n,a] <;> ring

lemma norton_mask_entry (t : ℚ) (a : V → ℚ) (i : V) :
    (M t * diagonal a * M (-t)) i i =
      a i + 4 * ((A) *ᵥ a) i - t ^ 2 / 49 * ((J) *ᵥ a) i := by
  have p : (M t * diagonal a * M (-t)) i i =
      ∑ j, ((if i = j then 1 else 0) + 4 * (A) i j - t ^ 2 / 49) * a j := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,(norton_mask_symm (G := G) (-t)).apply i j,
      ← norton_mask_diagonal]
    ring
  rw [p]
  simp [sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,Matrix.mulVec,
    TriangleForest.onesMatrix,dotProduct,mul_sum]

end Conway99.Correspondence
