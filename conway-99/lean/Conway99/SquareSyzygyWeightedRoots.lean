module

public import Conway99.SquareSyzygyRootDetection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "U" => modeImage G
local notation "N" => negativeImage G
local notation "D" => signs G
local notation "π₀" => signProjection G
local notation "𝓧" => squareSyzygyFields h univ

local notation "𝓐" => Matrix V V ℚ
local notation "𝓩" => (Matrix V V ℚ ⧸ (squareSpace G ⊔ negativeImage G))
local notation "π₁" => (Submodule.mkQ (squareSpace G ⊔ negativeImage G))
variable {r s : V → ℚ}

noncomputable def squareSyzygyWeightRows (h : G.IsSRGWith 99 14 1 2) :
    (V → ℚ) →ₗ[ℚ] ↥(squareSyzygyFields h univ) →ₗ[ℚ] Matrix V V ℚ where
  toFun r := (LinearMap.mulLeft ℚ (Matrix.diagonal r)).comp (squareSyzygyRootTable h)
  map_add' r s := by
    apply LinearMap.ext
    intro Y
    ext i j
    change (Matrix.diagonal (r+s) * squareSyzygyRootTable h Y) i j =
      (Matrix.diagonal r * squareSyzygyRootTable h Y) i j + (Matrix.diagonal s * squareSyzygyRootTable h Y) i j
    simp only [Matrix.diagonal_mul,Pi.add_apply,add_mul]
  map_smul' c r := by
    apply LinearMap.ext
    intro Y
    ext i j
    change (Matrix.diagonal (c • r) * squareSyzygyRootTable h Y) i j =
      c * (Matrix.diagonal r * squareSyzygyRootTable h Y) i j
    simp only [Matrix.diagonal_mul,Pi.smul_apply,smul_eq_mul,mul_assoc]

noncomputable def squareSyzygyWeightTest (h : G.IsSRGWith 99 14 1 2) :
    (V → ℚ) →ₗ[ℚ] ↥(squareSyzygyFields h univ) →ₗ[ℚ]
      (Matrix V V ℚ ⧸ (squareSpace G ⊔ negativeImage G)) where
  toFun r := (π₁).comp ((π₀).comp (squareSyzygyWeightRows h r))
  map_add' r s := by
    apply LinearMap.ext
    intro Z
    simp
  map_smul' c r := by
    apply LinearMap.ext
    intro Z
    simp

noncomputable def squareSyzygyWeightNullity (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ) :=
  finrank ℚ (LinearMap.ker (squareSyzygyWeightTest h r))

theorem squareSyzygy_weight_table (Y : ↥(𝓧)) (i j : V) :
    squareSyzygyWeightRows h r Y i j = r i * squareSyzygyRootTable h Y i j := by
  change (Matrix.diagonal r * squareSyzygyRootTable h Y) i j = _
  rw [Matrix.diagonal_mul]

theorem squareSyzygy_weight_test (Y : ↥(𝓧)) :
    Y ∈ LinearMap.ker (squareSyzygyWeightTest h r) ↔
      (π₀) (squareSyzygyWeightRows h r Y) ∈ (M) ⊔ (N) := by
  rw [LinearMap.mem_ker]
  exact Submodule.Quotient.mk_eq_zero ((M) ⊔ (N))

theorem squareSyzygy_unit_weight (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyWeightTest h 1 = squareSyzygyRootTest h := by
  have t : squareSyzygyWeightRows h 1 = squareSyzygyRootTable h := by
    apply LinearMap.ext
    intro Y
    ext i j
    rw [squareSyzygy_weight_table,Pi.one_apply,one_mul]
  change (π₁).comp ((π₀).comp (squareSyzygyWeightRows h 1)) = _
  rw [t]
  rfl

end Conway99.Correspondence
