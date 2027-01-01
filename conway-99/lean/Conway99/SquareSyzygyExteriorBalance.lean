module

public import Conway99.SquareSyzygyExteriorKernel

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

noncomputable def squareSyzygyExteriorChange (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank ℚ ↥(LinearMap.range (LinearMap.piMap (squareSyzygyExteriorRead G)) ⊓
    LinearMap.range (squareSyzygyExteriorMove G))

noncomputable def squareSyzygyExteriorFlat (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank ℚ (LinearMap.ker (squareSyzygyExteriorMove G))

noncomputable def squareSyzygyExteriorLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank ℚ ((∀ i : V, ↥(squareSyzygyExteriorSquares G i) → ℚ) ⧸
    (LinearMap.range (LinearMap.piMap (squareSyzygyExteriorRead G)) ⊔
      LinearMap.range (squareSyzygyExteriorMove G)))

theorem squareSyzygy_exterior_balance (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + squareSyzygyExteriorLoss G =
      35343 + (∑ i, squareSyzygyExteriorLocal G i) +
        squareSyzygyExteriorFlat G + squareSyzygyExteriorChange G := by
  have a := squareSyzygy_exterior_rank h
  have b := squareSyzygy_exterior_moves h
  have c := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (𝓟)) (LinearMap.range (T₀))
  have d := (LinearMap.range (𝓟) ⊔ LinearMap.range (T₀)).finrank_quotient_add_finrank
  rw [squareSyzygy_exterior_total h] at d
  unfold squareSyzygyExteriorLoss squareSyzygyExteriorFlat squareSyzygyExteriorChange
  omega

end Conway99.Correspondence
