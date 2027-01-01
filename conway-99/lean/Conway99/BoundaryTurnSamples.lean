module

public import Conway99.BoundaryTurnDependencies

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

variable {H : Finset V} {p q r : V}

local notation "O" => outerPoints G H
local notation "U" => triangleFringe G H
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "δ" => boundaryTurnLoss G
local notation "r₀" => boundaryTurnRank G

local notation "E₀" => boundaryTurnFlags G H
local notation "P₀" => boundaryTurnPaths G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "Q₀" => boundaryTurnFace G

local notation "ι₀" => boundaryTurnEmbedding G H
local notation "ρ₀" => boundaryTurnReading G H

def boundaryTurnSample (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    {n : ℕ} (a : Fin n → ↥(boundaryTurnFlags G H)) :
    (↥(boundaryTurnSquares G H) → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) where
  toFun w i := boundaryTurnReading G H w (a i)
  map_add' f g := by
    funext i
    exact congrFun (map_add (boundaryTurnReading G H) f g) (a i)
  map_smul' c f := by
    funext i
    exact congrFun (map_smul (boundaryTurnReading G H) c f) (a i)

noncomputable def boundaryTurnMissed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    {n : ℕ} (a : Fin n → ↥(boundaryTurnFlags G H)) :=
  finrank 𝔽 ↥(boundaryTurnDependencies G H ⊓ LinearMap.ker (boundaryTurnSample G H a))

theorem boundaryTurn_sample_count (h : G.IsSRGWith 99 14 1 2)
    {n : ℕ} (a : Fin n → ↥(E₀)) :
    2 * m₀ + 2 * δ + (Z₀).card ≤ 1968 + n + boundaryTurnMissed G H a := by
  have b := boundaryTurn_dependency_test h (boundaryTurnSample G H a)
  have c := Submodule.finrank_le (LinearMap.range (boundaryTurnSample G H a))
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at c
  unfold boundaryTurnMissed
  omega

theorem boundaryTurn_sample_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    {n : ℕ} (a : Fin n → ↥(E₀)) :
    2 * m₀ + 2 * δ ≤ 708 + n + boundaryTurnMissed G H a := by
  have b := boundaryTurn_sample_count h a
  have c := boundaryTurn_graph_size h t
  omega

theorem boundaryTurn_sample_upper (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    {n : ℕ} (a : Fin n → ↥(E₀)) (c : n + boundaryTurnMissed G H a ≤ 393 + 2 * δ) :
    m₀ ≤ 550 := by
  have b := boundaryTurn_sample_bound h t a
  omega

theorem boundaryTurn_sample_below (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (a : Fin 120 → ↥(E₀)) (c : boundaryTurnMissed G H a ≤ 71 + 2 * δ) :
    m₀ < 450 := by
  have b := boundaryTurn_sample_bound h t a
  omega

theorem boundaryTurn_active_test (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    (finrank 𝔽 (boundaryTurnDependencies G H) ≤ 393 + 2 * δ → m₀ ≤ 550) ∧
    (finrank 𝔽 (boundaryTurnDependencies G H) ≤ 191 + 2 * δ → m₀ < 450) := by
  have a := boundaryTurn_dependency_bound (H := H) h
  have b := boundaryTurn_graph_size h t
  omega

end Conway99.Correspondence
