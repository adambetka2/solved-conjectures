module

public import Conway99.LineStarCompanion

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

local notation "W" => edgeHalf G

local notation "L" => lineStarResponse G
local notation "σ" => exchangeDiagonals G

local notation "α" => lineStarAngle

local notation "E" => periodEdges G
local notation "Y₀" => lineStarCore G

local notation "D" => lineStarCompanion G
local notation "U" => L 3 (D X)
local notation "V₋" => L (-4) (F X)

theorem lineStar_response_positive (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    U = Y₀ X * A + (4 : ℚ) • Y₀ X := by
  rw [lineStarResponse_apply,lineStarCompanion_weight h p,lineStarCompanion_apply,
    lineStarCore_apply,lineStarTurn_apply,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_assoc,adjMatrix_sq_rat h]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    centered_rows h p.1,smul_zero]
  module

theorem lineStar_response_negative (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    V₋ = (3 : ℚ) • Y₀ X - Y₀ X * A := by
  rw [lineStarResponse_apply,lineStarForm_weight h p,
    lineStarCore_apply,lineStarTurn_apply,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_assoc,adjMatrix_sq_rat h,Matrix.neg_mul]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    centered_rows h p.1,smul_zero]
  change ((-4 : ℚ) + 2) • ((3 : ℚ) • X - X * A) - _ - _ = _
  module

theorem lineStar_response_sum (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    U + V₋ = (7 : ℚ) • Y₀ X := by
  rw [lineStar_response_positive h p,lineStar_response_negative h p]
  module

theorem lineStar_response_skew (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    U - (U)ᵀ = A * E X - E X * A ∧ V₋ - (V₋)ᵀ = E X * A - A * E X := by
  rw [(lineStarCompanion_mode h p).response_skew,(lineStarForm_mode h p).response_skew,
    lineStarCompanion_weight h p,lineStarForm_weight h p,Matrix.mul_neg,Matrix.neg_mul]
  exact ⟨rfl,by abel⟩

theorem lineStar_response_difference (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    (2 : ℚ) • U - (5 : ℚ) • V₋ = (7 : ℚ) • (Y₀ X * A - Y₀ X) := by
  rw [lineStar_response_positive h p,lineStar_response_negative h p]
  module

end Conway99.Correspondence
