module

public import Conway99.BoundaryTurnSelection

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

theorem boundaryTurn_choice (h : G.IsSRGWith 99 14 1 2) :
    ∃ H : Finset V, H.card = 31 ∧ B H ≤ 56 := by
  have a : boundaryTurnCost 31 = 56 := by decide
  rw [← a]
  exact boundaryTurn_sparse h 31 (by decide)

theorem boundaryTurn_classes (h : G.IsSRGWith 99 14 1 2) (s : H.card = 31)
    (e : B H ≤ 56) : 2 * m₀ + 2 * δ ≤ 792 + (η) H := by
  have u : H ≠ univ := by
    intro w
    rw [w,card_univ,h.card] at s
    omega
  have a := boundaryTurn_global_bound h u
  rw [s,show Nat.choose 31 2 = 465 by decide] at a
  omega

theorem boundaryTurn_class_upper (h : G.IsSRGWith 99 14 1 2) (s : H.card = 31)
    (e : B H ≤ 56) (w : (η) H ≤ 309) : m₀ ≤ 550 := by
  have a := boundaryTurn_classes h s e
  omega

theorem boundaryTurn_class_below (h : G.IsSRGWith 99 14 1 2) (s : H.card = 31)
    (e : B H ≤ 56) (w : (η) H ≤ 107) : m₀ < 450 := by
  have a := boundaryTurn_classes h s e
  omega

theorem boundaryTurn_class_test (h : G.IsSRGWith 99 14 1 2) (s : H.card = 31)
    (e : B H ≤ 56) :
    (450 ≤ m₀ → 108 + 2 * δ ≤ (η) H) ∧ (551 ≤ m₀ → 310 + 2 * δ ≤ (η) H) := by
  have a := boundaryTurn_classes h s e
  omega

end Conway99.Correspondence
