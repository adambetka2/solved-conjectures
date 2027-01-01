module

public import Conway99.SquareSyzygyExteriorRoot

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

noncomputable def squareSyzygyExteriorTable (h : G.IsSRGWith 99 14 1 2) :
    ↥(LinearMap.ker (squareSyzygyExteriorRoot h)) →ₗ[ℚ] Matrix V V ℚ where
  toFun Y := Matrix.of fun i => (Y.val.val i).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


theorem squareSyzygy_exterior_table (Y : ↥(LinearMap.ker (squareSyzygyExteriorRoot h))) (i : V) :
    (squareSyzygyExteriorTable h) Y i ∈ eigenspaceE G ⊓ LinearMap.ker (atNeighbors G i) := by
  refine ⟨(squareSyzygy_exterior_blind h Y.val).mp Y.property i,LinearMap.mem_ker.mpr ?_⟩
  funext j
  exact (Y.val.val i).property.1.edge ((G.mem_neighborFinset _ _).mp j.property)

noncomputable def squareSyzygyExteriorSamples (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    ↥(LinearMap.ker (squareSyzygyExteriorRoot h)) →ₗ[ℚ] (∀ i : ↥H, ↥(eigenspaceE G ⊓ LinearMap.ker (atNeighbors G i.val))) where
  toFun Y i := ⟨(squareSyzygyExteriorTable h) Y i.val,squareSyzygy_exterior_table Y i.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def squareSyzygyExteriorResidual (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  finrank ℚ (LinearMap.ker (squareSyzygyExteriorSamples h H))

theorem squareSyzygy_exterior_residual (Y : ↥(LinearMap.ker (squareSyzygyExteriorRoot h))) :
    Y ∈ LinearMap.ker (squareSyzygyExteriorSamples h H) ↔
      ∀ i ∈ H, ∀ j, (Y.val.val i).val i j = 0 := by
  constructor
  · intro p i m j
    exact congrFun (congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp p) ⟨i,m⟩)) j
  intro p
  apply LinearMap.mem_ker.mpr
  funext i
  exact Subtype.ext (funext (p i.val i.property))

lemma squareSyzygy_exterior_rank_nullity {D T : Type*} [AddCommMonoid D] [Module ℚ D] [Module.Finite ℚ D]
    [AddCommMonoid T] [Module ℚ T] (R : D →ₗ[ℚ] T) :
    finrank ℚ (LinearMap.range R) + finrank ℚ (LinearMap.ker R) = finrank ℚ D := by
  let _ : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℚ
  let _ : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℚ
  exact R.finrank_range_add_finrank_ker

theorem squareSyzygy_exterior_sample_bound (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    squareSyzygyExteriorBlind h ≤ 40 * H.card + squareSyzygyExteriorResidual h H := by
  have b := Submodule.finrank_le (LinearMap.range (squareSyzygyExteriorSamples h H))
  have freeFor (S : Submodule ℚ (V → ℚ)) : Module.Free ℚ ↥S :=
    Module.Free.of_divisionRing ℚ ↥S
  have : ∀ i : ↥H, Module.Free ℚ ↥(eigenspaceE G ⊓ LinearMap.ker (atNeighbors G i.val)) :=
    fun i => freeFor _
  rw [finrank_pi_fintype] at b
  simp only [fun i => (local_dimensions h i).1,sum_const,card_univ,Fintype.card_coe,
    smul_eq_mul] at b
  have c := squareSyzygy_exterior_rank_nullity (squareSyzygyExteriorSamples h H)
  unfold squareSyzygyExteriorBlind squareSyzygyExteriorResidual
  omega

end Conway99.Correspondence
