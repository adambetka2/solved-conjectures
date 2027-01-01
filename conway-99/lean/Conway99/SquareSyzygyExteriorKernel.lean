module

public import Conway99.SquareSyzygyExteriorCondition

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

noncomputable def squareSyzygyExteriorLocal (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (i : V) := finrank ℚ (LinearMap.ker (squareSyzygyExteriorRead G i))

noncomputable def squareSyzygyExteriorEquiv (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ↥(LinearMap.ker (LinearMap.piMap (squareSyzygyExteriorRead G))) ≃ₗ[ℚ]
      (∀ i : V, ↥(LinearMap.ker (squareSyzygyExteriorRead G i))) where
  toFun X i := ⟨X.val i,LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp X.property) i)⟩
  invFun Y := ⟨fun i => (Y i).val, LinearMap.mem_ker.mpr
    (funext fun i => LinearMap.mem_ker.mp (Y i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem squareSyzygy_exterior_kernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    finrank ℚ (LinearMap.ker (LinearMap.piMap (squareSyzygyExteriorRead G))) =
      ∑ i, squareSyzygyExteriorLocal G i := by
  have freeFor (S : Submodule ℚ ↥(squareSpace G)) : Module.Free ℚ ↥S :=
    Module.Free.of_divisionRing ℚ ↥S
  have : ∀ i : V, Module.Free ℚ ↥(LinearMap.ker (squareSyzygyExteriorRead G i)) :=
    fun i => freeFor _
  rw [(squareSyzygyExteriorEquiv G).finrank_eq,finrank_pi_fintype]
  rfl

theorem squareSyzygy_exterior_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (LinearMap.range (𝓟)) + ∑ i, squareSyzygyExteriorLocal G i = 99 * m₀ := by
  rw [← squareSyzygy_exterior_kernel G,LinearMap.finrank_range_add_finrank_ker,
    finrank_pi_fintype,sum_const,card_univ,h.card,smul_eq_mul]

theorem squareSyzygy_exterior_total (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (∀ i : V, ↥((Σ₀) i) → ℚ) = 106029 := by
  rw [finrank_pi_fintype]
  simp [squareSyzygy_exterior_squares h,h.card]

theorem squareSyzygy_exterior_moves (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (LinearMap.range (T₀)) + finrank ℚ (LinearMap.ker (T₀)) = 70686 := by
  rw [LinearMap.finrank_range_add_finrank_ker,finrank_pi,Fintype.card_coe,
    squareSyzygy_exterior_triples h]

end Conway99.Correspondence
