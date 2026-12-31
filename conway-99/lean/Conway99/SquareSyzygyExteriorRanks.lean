module

public import Conway99.SquareSyzygyExteriorNeighbor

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

lemma squareSyzygy_exterior_joint {D W I : Type*} [Fintype I] [AddCommMonoid D]
    [Module ℚ D] [Module.Finite ℚ D] [AddCommGroup W] [Module ℚ W]
    (T : I → D →ₗ[ℚ] W) :
    finrank ℚ (LinearMap.range (LinearMap.pi T)) ≤
      ∑ i, finrank ℚ (LinearMap.range (T i)) := by
  let f := LinearMap.pi fun i => (T i).rangeRestrict
  have b : LinearMap.ker f = LinearMap.ker (LinearMap.pi T) := by
    ext Y
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · exact fun a => funext fun i => congrArg Subtype.val (congrFun a i)
    exact fun a => funext fun i => Subtype.ext (congrFun a i)
  have a := squareSyzygy_exterior_rank_nullity f
  have c := squareSyzygy_exterior_rank_nullity (LinearMap.pi T)
  have d := Submodule.finrank_le (LinearMap.range f)
  have fr (S : Submodule ℚ W) : Module.Free ℚ ↥S := Module.Free.of_divisionRing ℚ _
  have : ∀ i, Module.Free ℚ ↥(LinearMap.range (T i)) := fun i => fr _
  rw [b] at a
  rw [finrank_pi_fintype] at d
  omega

theorem squareSyzygy_exterior_at_rank (h : G.IsSRGWith 99 14 1 2) (x i : V) :
    finrank ℚ (LinearMap.range (squareSyzygyExteriorAt h x i)) ≤
      if i = x then 0 else if G.Adj i x then 42 else 43 := by
  by_cases a : i = x
  · subst i
    rw [squareSyzygy_exterior_at_self,LinearMap.range_zero,finrank_bot]
    exact Nat.zero_le _
  rw [ite_eq_right a]
  split
  next e =>
    have p : LinearMap.range (squareSyzygyExteriorAt h x i) ≤
        eigenspaceF G ⊓ LinearMap.ker (pairCutPointEval {i,x}) := by
      rintro _ ⟨Y,rfl⟩
      refine ⟨(squareSyzygy_exterior_project_mem h (Y.val.val i) x).1,LinearMap.mem_ker.mpr ?_⟩
      funext j
      change squareSyzygyExteriorAt h x i Y j.val = 0
      rcases mem_insert.mp j.property with b|b
      · rw [b,squareSyzygy_exterior_at_edge e]
      rw [mem_singleton.mp b]
      exact squareSyzygy_exterior_project_at h (Y.val.val i) x
    have d := (pairCut_point_cost h (S:={i,x}) (by rw [card_pair a]; decide)).1
    rw [card_pair a] at d
    exact (Submodule.finrank_mono p).trans (by omega)
  have p : LinearMap.range (squareSyzygyExteriorAt h x i) ≤ squareSyzygyRootModes G x := by
    rintro _ ⟨Y,rfl⟩
    exact squareSyzygy_exterior_project_mem h (Y.val.val i) x
  exact (Submodule.finrank_mono p).trans_eq (squareSyzygy_exterior_root_modes h x)

end Conway99.Correspondence
