module

public import Conway99.BoundaryTurnCuts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

variable {H K : Finset V}

local notation "N" => G.neighborFinset
local notation "F" => Diagonal.across G

local notation "B" => boundaryTurnInternal G

local notation "L" => boundaryTurnLocal G

local notation "W" => boundaryTurnSides G
local notation "P" => boundaryTurnPerimeters G

local notation "η" => fun H => finrank 𝔽 (boundaryTurnClasses G H)
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "δ" => boundaryTurnLoss G
local notation "r₀" => boundaryTurnRank G

theorem boundaryTurn_local_rank (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ) :
    71 * H.card ≤ finrank 𝔽 ((L H).map (T)) + (η) H + H.card.choose 2 + 10 * B H := by
  have a := boundaryTurn_class_count h H
  have b := boundaryTurn_perimeter_count h l
  have c := image_dimension (L H) (T)
  have d := boundaryTurn_local_size h H
  dsimp only
  omega

theorem boundaryTurn_global_rank (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ) :
    71 * H.card ≤ r₀ + (η) H + H.card.choose 2 + 10 * B H := by
  have sub : L H ≤ S := fun _ p => p.1
  have a : finrank 𝔽 ((L H).map (T)) ≤ r₀ :=
    Submodule.finrank_mono (Submodule.map_mono sub)
  have d := boundaryTurn_local_rank h l
  omega

theorem boundaryTurn_global_bound (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ) :
    2 * m₀ + 2 * δ + 71 * H.card ≤ 1968 + (η) H + H.card.choose 2 + 10 * B H := by
  have a := boundaryTurn_global_rank h l
  have b := boundaryTurn_balance h
  omega

theorem boundaryTurn_upper (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ)
    (a : (η) H + H.card.choose 2 + 10 * B H + 867 ≤ 71 * H.card) : m₀ ≤ 550 := by
  have b := boundaryTurn_global_bound h l
  omega

theorem boundaryTurn_below (h : G.IsSRGWith 99 14 1 2) (l : H ≠ univ)
    (a : (η) H + H.card.choose 2 + 10 * B H + 1069 ≤ 71 * H.card) : m₀ < 450 := by
  have b := boundaryTurn_global_bound h l
  omega

end Conway99.Correspondence
