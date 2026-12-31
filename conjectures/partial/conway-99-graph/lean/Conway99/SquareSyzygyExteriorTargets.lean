module

public import Conway99.SquareSyzygyExteriorFlat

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

variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

theorem squareSyzygy_exterior_targets (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ m₀ ↔ 9207 + (B₀) ≤ (∑ i, (E₀) i) + (F₀) + (C₀)) ∧
    (m₀ ≤ 550 ↔ (∑ i, (E₀) i) + (F₀) + (C₀) ≤ 19205 + (B₀)) ∧
    (m₀ < 450 ↔ (∑ i, (E₀) i) + (F₀) + (C₀) ≤ 9206 + (B₀)) := by
  have t := squareSyzygy_exterior_balance h
  omega

theorem squareSyzygy_exterior_reduce (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + (B₀) ≤ 37666 + (∑ i, (E₀) i) + (C₀) := by
  have t := squareSyzygy_exterior_balance h
  have b := squareSyzygy_exterior_ceiling h
  omega

theorem squareSyzygy_exterior_target (h : G.IsSRGWith 99 14 1 2)
    (b : (∑ i, (E₀) i) + (C₀) ≤ 16882 + (B₀)) : m₀ ≤ 550 := by
  have t := squareSyzygy_exterior_reduce h
  omega

theorem squareSyzygy_exterior_below (h : G.IsSRGWith 99 14 1 2)
    (b : (∑ i, (E₀) i) + (C₀) ≤ 6883 + (B₀)) : m₀ < 450 := by
  have t := squareSyzygy_exterior_reduce h
  omega

end Conway99.Correspondence
