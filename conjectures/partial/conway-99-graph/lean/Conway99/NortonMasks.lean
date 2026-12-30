module

public import Conway99.NortonDimension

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

def nortonMask (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :=
  pairCutFrame G + (t / 7) • TriangleForest.onesMatrix V

local notation "M" => nortonMask G

def nortonSchur (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :
    Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ where
  toFun X := Matrix.of fun i j =>
    F (nortonBlock G X)
      ((nortonMask G t).col i * (nortonMask G t).col j)
      ((nortonMask G (-t)).col i * (nortonMask G (-t)).col j)
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply,map_add,pairCutForm,Matrix.add_mulVec,dotProduct_add,
      Matrix.add_apply]
  map_smul' t X := by
    ext i j
    simp only [Matrix.of_apply,map_smul,pairCutForm,Matrix.smul_mulVec,dotProduct_smul,
      Matrix.smul_apply,RingHom.id_apply]

def nortonRow (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) (i j : V) :=
  (pairCutFrame G).col i * (pairCutFrame G).col j + t • (δ i + δ j)

local notation "L" => nortonSchur G
local notation "w" => nortonRow G

lemma norton_schur (X : Matrix V V ℚ) (t : ℚ) (i j : V) :
    L t X i j =
      F (B X) ((M t).col i * (M t).col j) ((M (-t)).col i * (M (-t)).col j) := rfl

omit [Fintype V] in
lemma norton_mask_symm (t : ℚ) : (M t).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  simp only [nortonMask,Matrix.add_apply,Matrix.smul_apply,TriangleForest.onesMatrix,
    Matrix.of_apply,(pairCut_frame_symm (G := G)).apply i j]

omit [Fintype V] in
lemma norton_mask_product (t : ℚ) (i j : V) :
    (M t).col i * (M t).col j =
      (R).col i * (R).col j + (t / 7) • ((R).col i + (R).col j) +
      (t / 7) ^ 2 • (1 : V → ℚ) := by
  ext x
  simp only [nortonMask,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
    Matrix.col_apply,Matrix.add_apply,Matrix.smul_apply,TriangleForest.onesMatrix,
    Matrix.of_apply,smul_eq_mul]
  ring

lemma norton_block_center (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) :
    B X *ᵥ 1 = 0 ∧ (B X)ᵀ *ᵥ 1 = 0 := by
  have p := shift_centered h m.2
  have a : B X * J = 0 := by
    rw [norton_block,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,
      p,Matrix.mul_zero,smul_zero,zero_add,smul_zero]
  have z := norton_symmetrize m
  rw [← z,Matrix.add_mul,a,zero_add] at p
  exact ⟨(pairCut_center _).mpr a,(pairCut_center _).mpr p⟩

lemma norton_block_frame (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) :
    R * B X = (7 : ℚ) • B X ∧ B X * R = (-7 : ℚ) • B X := by
  unfold pairCutFrame
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_smul,norton_left h m,norton_right h m]
  constructor <;> module

end Conway99.Correspondence
