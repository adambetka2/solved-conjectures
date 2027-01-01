module

public import Conway99.SquareSyzygyExteriorProjection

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

noncomputable def squareSyzygyExteriorRoot (h : G.IsSRGWith 99 14 1 2) :
    ↥(𝓧) →ₗ[ℚ] (∀ i : V, ↥(squareSyzygyRootModes G i)) where
  toFun Y i := ⟨(π₀) *ᵥ (Y.val i).val i,squareSyzygy_exterior_project_mem h (Y.val i) i⟩
  map_add' Y Z := by
    funext i
    apply Subtype.ext
    exact Matrix.mulVec_add (π₀) ((Y.val i).val i) ((Z.val i).val i)
  map_smul' c Y := by
    funext i
    apply Subtype.ext
    exact Matrix.mulVec_smul (π₀) c ((Y.val i).val i)

noncomputable def squareSyzygyExteriorBlind (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ (LinearMap.ker (squareSyzygyExteriorRoot h))

theorem squareSyzygy_exterior_blind (h : G.IsSRGWith 99 14 1 2) (Y : ↥(𝓧)) :
    Y ∈ LinearMap.ker (squareSyzygyExteriorRoot h) ↔ ∀ i, (Y.val i).val i ∈ (𝓔) := by
  constructor
  · intro a i
    apply (squareSyzygy_exterior_project_zero h _ i).mp
    exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp a) i)
  intro a
  apply LinearMap.mem_ker.mpr
  funext i
  exact Subtype.ext ((squareSyzygy_exterior_project_zero h _ i).mpr (a i))

theorem squareSyzygy_exterior_root_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (LinearMap.range (squareSyzygyExteriorRoot h)) ≤ 4257 := by
  have b := Submodule.finrank_le (LinearMap.range (squareSyzygyExteriorRoot h))
  have freeFor (S : Submodule ℚ (V → ℚ)) : Module.Free ℚ ↥S :=
    Module.Free.of_divisionRing ℚ ↥S
  have : ∀ i : V, Module.Free ℚ ↥(squareSyzygyRootModes G i) := fun i => freeFor _
  rw [finrank_pi_fintype] at b
  simp only [squareSyzygy_exterior_root_modes h,sum_const,card_univ,h.card,smul_eq_mul] at b
  exact b

theorem squareSyzygy_exterior_blind_bound (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + (B₀) ≤ 41923 + squareSyzygyExteriorBlind h := by
  have b := squareSyzygy_exterior_root_rank h
  have c := LinearMap.finrank_range_add_finrank_ker (K:=ℚ) (V:=↥(squareSyzygyExteriorFields G))
    (V₂:=(∀ i : V, ↥(squareSyzygyRootModes G i))) (squareSyzygyExteriorRoot h)
  have d := squareSyzygy_exterior_field_bound h
  unfold squareSyzygyExteriorBlind
  omega

end Conway99.Correspondence
