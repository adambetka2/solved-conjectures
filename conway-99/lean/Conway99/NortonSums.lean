module

public import Conway99.NortonContraction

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

lemma norton_sum_entry (X : Matrix V V ℚ) (t : ℚ) (i : V) :
    ∑ j, L t X i j =
      (M t * Matrix.hadamard (B X) (M t * M (-t)) * M (-t)) i i := by
  simp only [norton_schur,pairCutForm,dotProduct,Matrix.mulVec,Pi.mul_apply,Matrix.col_apply,
    Matrix.mul_apply,Matrix.hadamard_apply,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  rw [(norton_mask_symm (G := G) t).apply i x,
    (norton_mask_symm (G := G) (-t)).apply y j]
  ring

lemma norton_mask_split (h : G.IsSRGWith 99 14 1 2) (Y : Matrix V V ℚ) (t : ℚ) :
    Matrix.hadamard Y (M t * M (-t)) =
      (49 : ℚ) • diagonal (Matrix.diag Y) + (8 - 99 * t ^ 2 / 49) • Y := by
  rw [norton_mask_pair h t]
  ext i j
  by_cases n : i = j
  · subst j
    simp [Matrix.hadamard_apply,TriangleForest.onesMatrix]
    ring
  simp [Matrix.hadamard_apply,TriangleForest.onesMatrix,n]
  ring

theorem norton_sum (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) (t : ℚ) (i : V) :
    ∑ j, L t X i j = 196 * ((A) *ᵥ Matrix.diag (B X)) i +
      (99 * t ^ 2 - 343) * B X i i - t ^ 2 * ((J) *ᵥ Matrix.diag (B X)) i := by
  rw [norton_sum_entry,norton_mask_split h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,norton_mask_cross h m,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    norton_mask_entry,Matrix.diag_apply]
  ring

def nortonCoefficient (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (t : ℚ) :=
  (196 : ℚ) • G.adjMatrix ℚ + (99 * t ^ 2 - 343) • (1 : Matrix V V ℚ) -
    t ^ 2 • TriangleForest.onesMatrix V

theorem norton_sum_vector (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) (t : ℚ) :
    L t X *ᵥ 1 = nortonCoefficient G t *ᵥ Matrix.diag (B X) := by
  rw [nortonCoefficient,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.diag_apply]
  simpa only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one] using norton_sum h m t i

end Conway99.Correspondence
