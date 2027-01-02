module

public import Conway99.SquareSyzygyExteriorProbe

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

theorem squareSyzygy_exterior_weak (h : G.IsSRGWith 99 14 1 2)
    (a : squareSyzygyExteriorResidual h univ ≤ 8665 + (B₀)) :
    m₀ ≤ 550 := by
  by_contra! p
  have b := squareSyzygy_exterior_high h p
  omega

theorem squareSyzygy_exterior_sparse (h : G.IsSRGWith 99 14 1 2)
    (s : H.card = 34) (a : squareSyzygyExteriorResidual h Hᶜ ≤ 26 + (B₀)) :
    m₀ < 450 := by
  by_contra! p
  have b := squareSyzygy_exterior_obstruction h p s
  omega

theorem squareSyzygy_exterior_probe_upper (h : G.IsSRGWith 99 14 1 2)
    (w : Fin 22 → V → ℚ)
    (a : squareSyzygyExteriorMiss h w ≤ 503 + (B₀)) :
    m₀ ≤ 550 := by
  have b := squareSyzygy_exterior_probes h w
  omega

theorem squareSyzygy_exterior_probe_below (h : G.IsSRGWith 99 14 1 2)
    (w : Fin 5 → V → ℚ)
    (a : squareSyzygyExteriorMiss h w ≤ 376 + (B₀)) :
    m₀ < 450 := by
  have b := squareSyzygy_exterior_probes h w
  omega

theorem squareSyzygy_exterior_probe_tight (h : G.IsSRGWith 99 14 1 2)
    (w : V → ℚ)
    (a : Function.Injective (squareSyzygyExteriorProbe h w)) :
    m₀ ≤ 427 := by
  have b := squareSyzygy_exterior_blind_bound h
  have c := Submodule.finrank_le (LinearMap.range (squareSyzygyExteriorProbe h w))
  rw [LinearMap.finrank_range_of_inj a] at c
  unfold squareSyzygyExteriorBlind at b
  omega

end Conway99.Correspondence
