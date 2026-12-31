module

public import Conway99.SquareSyzygyMinimalModes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

open TriangleForest
local notation "π₀" => projF G
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "W₀" => squareSyzygyOuterNodes G g t
variable {S T : Finset V}
open scoped Classical
local notation "M₀" => squareSyzygyMates G g t
local notation "B₁" => squareSyzygyMateMap G g t
local notation "A" => G.adjMatrix ℚ
local notation "J₁" => squareSyzygyMinimalTest G g t
local notation "N₁" => LinearMap.ker (J₁)
def squareSyzygyInducedSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (b : ℚ) : Submodule ℚ (V → ℚ) where
  carrier := {w | (∀ i, i ∉ H → w i = 0) ∧ (∀ i ∈ H, (G.adjMatrix ℚ *ᵥ w) i = b * w i)}
  add_mem' := by
    rintro u v ⟨a,d⟩ ⟨c,f⟩
    constructor
    · intro i m
      simp [a i m,c i m]
    intro i m
    rw [Matrix.mulVec_add,Pi.add_apply,Pi.add_apply,d i m,f i m,mul_add]
  smul_mem' := by
    rintro r u ⟨a,d⟩
    constructor
    · intro i m
      simp [a i m]
    intro i m
    rw [Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,d i m,smul_eq_mul,smul_eq_mul]
    ring
  zero_mem' := by simp

noncomputable def squareSyzygyOutsideMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
  Matrix.mulVecLin (G.adjMatrix ℚ) - (2 : ℚ) • LinearMap.id

local notation "D₁" => squareSyzygyOutsideMap G

omit [DecidableEq V] in
lemma squareSyzygy_outside_map_apply (w : V → ℚ) (i : V) :
    (D₁) w i = ((A) *ᵥ w) i - 2 * w i := rfl

lemma squareSyzygy_outside_shift (h : G.IsSRGWith 99 14 1 2)
    {w : V → ℚ} (a : ∑ i, w i = 0) (i : V) :
    ((A) *ᵥ (D₁) w) i = 6 * w i - 3 * (D₁) w i := by
  have b : (TriangleForest.onesMatrix V *ᵥ w) i = 0 := by
    simpa [Matrix.mulVec,dotProduct,TriangleForest.onesMatrix] using a
  change ((A) *ᵥ ((A) *ᵥ w - (2:ℚ) • w)) i = _
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,mulVec_mulVec,adjMatrix_sq_rat h]
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,b,squareSyzygy_outside_map_apply]
  ring

lemma squareSyzygy_minimal_inside (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    (N₁) ≤ squareSyzygyInducedSpace G (P₀) 2 :=
  fun _ r => ⟨fun _ a => squareSyzygy_minimal_support r a,
    fun _ m => squareSyzygy_minimal_induced h p q e r m⟩

lemma squareSyzygy_minimal_outside (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    (N₁).map (D₁) ≤ squareSyzygyInducedSpace G (P₀)ᶜ (-3) := by
  rintro _ ⟨w,r,rfl⟩
  constructor
  · intro i m
    rw [squareSyzygy_outside_map_apply,squareSyzygy_minimal_induced h p q e r (by simpa using m),sub_self]
  intro i m
  rw [squareSyzygy_outside_shift h (squareSyzygy_minimal_center h p q e r),
    squareSyzygy_minimal_support r (mem_compl.mp m)]
  ring

end Conway99.Correspondence
