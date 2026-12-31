module

public import Conway99.SquareSyzygyExteriorPencil
public import Conway99.NeighborModeSpace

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

variable {h : G.IsSRGWith 99 14 1 2}

local notation "𝓚" => LinearMap.ker (squareSyzygyExteriorRoot h)

omit [DecidableEq V] in
lemma squareSyzygy_exterior_mul (X : ↥(𝓜)) (x i : V) :
    ((A) *ᵥ X.val x) i = ((A) * X.val) i x := by
  have p : Opposed G X.val := X.property.1
  change (∑ j, (A) i j * X.val x j) = _
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun j _ => congrArg ((A) i j * ·) (p.symm.apply j x)

lemma squareSyzygy_exterior_neighbor (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (a : X.val i ∈ (𝓔)) (e : G.Adj i x) :
    ((π₀) *ᵥ X.val x) i = 0 := by
  have p : Opposed G X.val := X.property.1
  have q : X.val ∈ extendedSquares G ⊓ mixed G := ⟨Submodule.mem_sup_left X.property.1,X.property.2⟩
  have s := neighborMode_mixed q i x
  have b := congrFun ((mem_eigenspaceE_iff _).mp a) x
  rw [squareSyzygy_exterior_mul,Pi.smul_apply,smul_eq_mul,p.edge e,mul_zero] at b
  rw [b,p.edge e,add_zero,add_zero] at s
  rw [squareSyzygy_exterior_project h]
  simp only [Pi.smul_apply,Pi.sub_apply,p.edge e.symm,squareSyzygy_exterior_mul,s,
    smul_eq_mul,mul_zero,sub_zero]

noncomputable def squareSyzygyExteriorAt (h : G.IsSRGWith 99 14 1 2)
    (x i : V) : ↥(LinearMap.ker (squareSyzygyExteriorRoot h)) →ₗ[ℚ] (V → ℚ) where
  toFun Y := (π₀) *ᵥ (Y.val.val i).val x
  map_add' Y Z := Matrix.mulVec_add (π₀) ((Y.val.val i).val x) ((Z.val.val i).val x)
  map_smul' c Y := Matrix.mulVec_smul (π₀) c ((Y.val.val i).val x)

theorem squareSyzygy_exterior_at_self (h : G.IsSRGWith 99 14 1 2) (x : V) :
    squareSyzygyExteriorAt h x x = 0 := by
  apply LinearMap.ext
  intro Y
  exact (squareSyzygy_exterior_project_zero h _ x).mpr
    ((squareSyzygy_exterior_blind h _).mp Y.property x)

theorem squareSyzygy_exterior_at_edge (e : G.Adj i x) (Y : ↥(𝓚)) :
    squareSyzygyExteriorAt h x i Y i = 0 :=
  squareSyzygy_exterior_neighbor h (Y.val.val i) ((squareSyzygy_exterior_blind h _).mp
    Y.property i) e

end Conway99.Correspondence
