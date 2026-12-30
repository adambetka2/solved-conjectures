module

public import Conway99.NortonSchur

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

def nortonTable (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :
    (V → ℚ) →ₗ[ℚ] Matrix V V ℚ where
  toFun f := nortonMask G t * diagonal f * nortonMask G t
  map_add' f g := by
    rw [← show (fun i => f i + g i) = f + g from rfl,← Matrix.diagonal_add,
      Matrix.mul_add,Matrix.add_mul]
  map_smul' c f := by
    rw [Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def nortonTensor (a b : V → ℚ) := vecMulVec a b + vecMulVec b a

lemma norton_table (t : ℚ) (a : V → ℚ) (i j : V) :
    nortonTable G t a i j = a ⬝ᵥ ((M t).col i * (M t).col j) := by
  change (M t * diagonal a * M t) i j = _
  rw [Matrix.mul_apply,dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,(norton_mask_symm (G := G) t).apply k i,
    Pi.mul_apply,Matrix.col_apply,Matrix.col_apply]
  ring

omit [DecidableEq V] in
lemma norton_tensor_mem (p : (A) *ᵥ a = (3 : ℚ) • a) (q : (A) *ᵥ b = (-4 : ℚ) • b) :
    nortonTensor a b ∈ mixed G := by
  have p' : a ᵥ* (A) = (3 : ℚ) • a := by
    rw [← Matrix.mulVec_transpose,TriangleForest.adjMatrix_transpose,p]
  have q' : b ᵥ* (A) = (-4 : ℚ) • b := by
    rw [← Matrix.mulVec_transpose,TriangleForest.adjMatrix_transpose,q]
  constructor
  · change (nortonTensor a b)ᵀ = _
    rw [nortonTensor,Matrix.transpose_add,Matrix.transpose_vecMulVec,
      Matrix.transpose_vecMulVec,add_comm]
  change shift G (nortonTensor a b) = 0
  rw [shift_apply,nortonTensor,Matrix.mul_add,Matrix.add_mul,Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,p,q,p',q',
    Matrix.smul_vecMulVec,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,Matrix.vecMulVec_smul]
  module

lemma norton_tensor_block (p : (A) *ᵥ a = (3 : ℚ) • a)
    (q : (A) *ᵥ b = (-4 : ℚ) • b) :
    B (nortonTensor a b) = vecMulVec a b := by
  rw [norton_block,nortonTensor,Matrix.mul_add,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,p,q,
    Matrix.smul_vecMulVec,Matrix.smul_vecMulVec]
  module

omit [DecidableEq V] in
lemma norton_tensor_form (a b c d : V → ℚ) :
    F (vecMulVec a b) c d = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [pairCutForm,dotProduct,Matrix.mulVec,Matrix.vecMulVec_apply]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem norton_tensor_product (p : (A) *ᵥ a = (3 : ℚ) • a)
    (q : (A) *ᵥ b = (-4 : ℚ) • b) (t : ℚ) :
    L t (nortonTensor a b) = Matrix.hadamard (nortonTable G t a) (nortonTable G (-t) b) := by
  ext i j
  rw [norton_schur,norton_tensor_block p q,Matrix.hadamard_apply,norton_table,
    norton_table,norton_tensor_form]

end Conway99.Correspondence
