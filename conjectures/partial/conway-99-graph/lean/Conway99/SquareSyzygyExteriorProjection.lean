module

public import Conway99.SquareSyzygyExteriorFields

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
open scoped Classical
local notation "W₀" => squareSyzygyOuterNodes G 0 0
local notation "R₀" => squareSyzygyRootPairs G 0 0
local notation "L₀" => SquareSyzygyLevel G 0 0
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)

local notation "Σ₀" => squareSyzygyExteriorSquares G
local notation "Ω" => (↥(W₀) → ℚ)
local notation "𝓜" => squareSpace G

local notation "δ₀" => squareSyzygyExteriorPad G
local notation "P₀" => squareSyzygyExteriorRead G
local notation "T₀" => squareSyzygyExteriorMove G

local notation "m₀" => finrank ℚ (squareSpace G)
local notation "𝓟" => LinearMap.piMap (squareSyzygyExteriorRead G)

variable {S : Finset V}
local notation "G₀" => squareSyzygyGradient G
local notation "F₀" => squareSyzygyExteriorFlat G
local notation "E₀" => squareSyzygyExteriorLocal G
local notation "C₀" => squareSyzygyExteriorChange G
local notation "B₀" => squareSyzygyExteriorLoss G

open TriangleForest
local notation "𝓧" => squareSyzygyExteriorFields G
local notation "A" => G.adjMatrix ℚ
local notation "π₀" => projF G
local notation "𝓕" => eigenspaceF G
local notation "𝓔" => eigenspaceE G

lemma squareSyzygy_exterior_project (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (i : V) :
    (π₀) *ᵥ X.val i = (1/7 : ℚ) • ((3:ℚ) • X.val i - (A) *ᵥ X.val i) := by
  have b : TriangleForest.onesMatrix V *ᵥ X.val i = 0 := by
    funext j
    change (∑ k, (1:ℚ) * X.val i k) = 0
    simpa only [one_mul] using squareSyzygy_mixed_total h X.property i
  rw [projF,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.smul_mulVec,b,smul_zero,add_zero]

lemma squareSyzygy_exterior_project_zero (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (i : V) :
    (π₀) *ᵥ X.val i = 0 ↔ X.val i ∈ (𝓔) := by
  rw [squareSyzygy_exterior_project h,smul_eq_zero,mem_eigenspaceE_iff,
    sub_eq_zero,eq_comm (a:=(3:ℚ) • X.val i)]
  norm_num

lemma squareSyzygy_exterior_project_at (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (i : V) :
    ((π₀) *ᵥ X.val i) i = 0 := by
  have p : Opposed G X.val := X.property.1
  have b : ((A) *ᵥ X.val i) i = 0 := by
    change (∑ j, (A) i j * X.val i j) = 0
    refine sum_eq_zero fun j _ => ?_
    rw [_root_.SimpleGraph.adjMatrix_apply]
    split
    next e => rw [p.edge e,mul_zero]
    rw [zero_mul]
  rw [squareSyzygy_exterior_project h]
  simp [p.diag,b]

noncomputable def squareSyzygyRootModes (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (i : V) := eigenspaceF G ⊓ LinearMap.ker (pairCutPointEval {i})

theorem squareSyzygy_exterior_root_modes (h : G.IsSRGWith 99 14 1 2) (i : V) :
    finrank ℚ (squareSyzygyRootModes G i) = 43 := by
  have b := (pairCut_point_cost h (S:={i}) (by simp)).1
  rw [card_singleton] at b
  unfold squareSyzygyRootModes
  omega

lemma squareSyzygy_exterior_project_mem (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (i : V) :
    (π₀) *ᵥ X.val i ∈ squareSyzygyRootModes G i := by
  constructor
  · rw [← range_projF_eq_eigenspaceF h]
    exact ⟨X.val i,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  change ((π₀) *ᵥ X.val i) j.val = 0
  rw [mem_singleton.mp j.property,squareSyzygy_exterior_project_at h]

end Conway99.Correspondence
