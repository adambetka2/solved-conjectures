module

public import Conway99.NortonSums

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

local notation "D" => nortonCoefficient G

lemma norton_coefficient_one (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    projOne V * D t = (2401 : ℚ) • projOne V := by
  have p : projOne V * J = (99 : ℚ) • projOne V := by
    rw [projOne,Matrix.smul_mul,TriangleForest.ones_mul_ones h]
    module
  rw [nortonCoefficient,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,projOne_mul_adjMatrix h,p]
  module

lemma norton_coefficient_E (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    projE G * D t = (99 * t ^ 2 + 245) • projE G := by
  have p := projE_mul_projOne h
  rw [projOne,Matrix.mul_smul] at p
  have z := (smul_eq_zero.mp p).resolve_left (by norm_num)
  rw [nortonCoefficient,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,projE_mul_adjMatrix h,z,smul_zero]
  module

lemma norton_coefficient_F (h : G.IsSRGWith 99 14 1 2) (t : ℚ) :
    projF G * D t = (99 * t ^ 2 - 1127) • projF G := by
  have p := projF_mul_projOne h
  rw [projOne,Matrix.mul_smul] at p
  have z := (smul_eq_zero.mp p).resolve_left (by norm_num)
  rw [nortonCoefficient,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,projF_mul_adjMatrix h,z,smul_zero]
  module

lemma norton_coefficient_kernel (h : G.IsSRGWith 99 14 1 2) (p : D t *ᵥ a = 0) :
    a = 0 := by
  have q : 99 * t ^ 2 - 1127 ≠ 0 := by
    intro z
    have ns : ¬IsSquare (1127 / 99 : ℚ) := by norm_num
    exact ns ((isSquare_iff_exists_sq _).mpr ⟨t,by linarith⟩)
  have f (Y : Matrix V V ℚ) (u : ℚ) (n : u ≠ 0) (e : Y * D t = u • Y) :
      Y *ᵥ a = 0 := by
    have g : Y *ᵥ D t *ᵥ a = 0 := by rw [p,Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec,e,Matrix.smul_mulVec] at g
    exact (smul_eq_zero.mp g).resolve_left n
  have s := f _ _ (by norm_num : (2401 : ℚ) ≠ 0) (norton_coefficient_one h t)
  have u := f _ _ (by positivity : 99 * t ^ 2 + 245 ≠ 0) (norton_coefficient_E h t)
  have v := f _ _ q (norton_coefficient_F h t)
  calc
    a = (1 : Matrix V V ℚ) *ᵥ a := (Matrix.one_mulVec _).symm
    _ = _ := by
      rw [← projOne_add_projE_add_projF (G := G),Matrix.add_mulVec,Matrix.add_mulVec,
        s,u,v,add_zero,add_zero]

theorem norton_row_criterion (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) (t : ℚ) :
    L t X *ᵥ 1 = 0 ↔ ∀ i, X i i = 0 := by
  rw [norton_sum_vector h m t]
  constructor
  · intro p i
    have z := congrFun (norton_coefficient_kernel h p) i
    change B X i i = 0 at z
    rw [← norton_diagonal m,z,mul_zero]
  intro d
  have z : Matrix.diag (B X) = 0 := by
    ext i
    rw [Matrix.diag_apply,Pi.zero_apply]
    linarith [norton_diagonal m i,d i]
  rw [z,Matrix.mulVec_zero]

lemma norton_zero_diagonal (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (p : L t X = 0) (i : V) : X i i = 0 :=
  (norton_row_criterion h m t).mp (by rw [p,Matrix.zero_mulVec]) i

end Conway99.Correspondence
