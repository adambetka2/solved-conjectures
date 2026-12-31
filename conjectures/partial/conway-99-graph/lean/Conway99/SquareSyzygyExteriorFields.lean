module

public import Conway99.SquareSyzygyExteriorTargets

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

noncomputable def squareSyzygyExteriorFields (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (V → ↥(squareSpace G)) :=
  (LinearMap.range (squareSyzygyExteriorMove G)).comap
    (LinearMap.piMap (squareSyzygyExteriorRead G))

local notation "𝓧" => squareSyzygyExteriorFields G

theorem squareSyzygy_exterior_fields (h : G.IsSRGWith 99 14 1 2) (Y : V → ↥(𝓜)) :
    Y ∈ (𝓧) ↔ ∃ f : Ω, ∀ i j u k v, (L₀) i j k → circuit G j u k v →
      (Y i).val j k = (δ₀) f {i,j,k} - (δ₀) f {i,u,v} := by
  constructor
  · rintro ⟨f,e⟩
    exact ⟨f,fun i => (squareSyzygy_exterior_circuit h (Y i) f i).mp (congrFun e.symm i)⟩
  rintro ⟨f,e⟩
  exact ⟨f,funext fun i => ((squareSyzygy_exterior_circuit h (Y i) f i).mpr (e i)).symm⟩

theorem squareSyzygy_exterior_image (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (squareSyzygyExteriorFields G).map (LinearMap.piMap (squareSyzygyExteriorRead G)) =
      LinearMap.range (LinearMap.piMap (squareSyzygyExteriorRead G)) ⊓
        LinearMap.range (squareSyzygyExteriorMove G) := by
  ext w
  constructor
  · rintro ⟨Y,m,rfl⟩
    exact ⟨⟨Y,rfl⟩,m⟩
  rintro ⟨⟨Y,rfl⟩,m⟩
  exact ⟨Y,m,rfl⟩

theorem squareSyzygy_exterior_dimension (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    finrank ℚ (squareSyzygyExteriorFields G) =
      (∑ i, squareSyzygyExteriorLocal G i) + squareSyzygyExteriorChange G := by
  have b : LinearMap.ker (LinearMap.piMap (squareSyzygyExteriorRead G)) ≤
      squareSyzygyExteriorFields G := by
    intro Y m
    apply Submodule.mem_comap.mpr
    rw [LinearMap.mem_ker.mp m]
    exact Submodule.zero_mem _
  have t := restrict_rank (squareSyzygyExteriorFields G)
    (LinearMap.piMap (squareSyzygyExteriorRead G))
  rw [inf_eq_right.mpr b,squareSyzygy_exterior_image,squareSyzygy_exterior_kernel] at t
  exact t.symm.trans (add_comm _ _)

theorem squareSyzygy_exterior_field_bound (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + (B₀) ≤ 37666 + finrank ℚ (𝓧) := by
  rw [squareSyzygy_exterior_dimension,← add_assoc]
  exact squareSyzygy_exterior_reduce h

end Conway99.Correspondence
