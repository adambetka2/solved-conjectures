module

public import Conway99.BoundaryTurnReadings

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

def boundaryTurnDependencies (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  LinearMap.ker ((turning G).comp (boundaryTurnEmbedding G H))

local notation "K₀" => boundaryTurnDependencies G H

theorem boundaryTurn_active_rank (h : G.IsSRGWith 99 14 1 2) :
    (Z₀).card ≤ r₀ + finrank 𝔽 (K₀) := by
  let f := (T).comp (ι₀)
  have a : finrank 𝔽 (LinearMap.range f) ≤ r₀ := by
    unfold f
    rw [LinearMap.range_comp]
    exact Submodule.finrank_mono (Submodule.map_mono (boundaryTurn_embedded h))
  have b := f.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at b
  change _ ≤ _ + finrank 𝔽 (LinearMap.ker f)
  omega

theorem boundaryTurn_dependency_bound (h : G.IsSRGWith 99 14 1 2) :
    2 * m₀ + 2 * δ + (Z₀).card ≤ 1968 + finrank 𝔽 (K₀) := by
  have a := boundaryTurn_active_rank (H := H) h
  have b := boundaryTurn_balance h
  omega

theorem boundaryTurn_dependency_test (h : G.IsSRGWith 99 14 1 2)
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] (f : (↥(Z₀) → 𝔽) →ₗ[𝔽] W) :
    2 * m₀ + 2 * δ + (Z₀).card ≤
      1968 + finrank 𝔽 (LinearMap.range f) + finrank 𝔽 ↥(K₀ ⊓ LinearMap.ker f) := by
  have m : (K₀).map f ≤ LinearMap.range f := by
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self f x
  have a := Submodule.finrank_mono m
  have b := image_dimension (K₀) f
  have c := boundaryTurn_dependency_bound (H := H) h
  omega

noncomputable def boundaryTurnResidual (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  finrank 𝔽 ↥(boundaryTurnDependencies G H ⊓ LinearMap.ker (boundaryTurnReading G H))

theorem boundaryTurn_residual_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    2 * m₀ + 2 * δ ≤ 1067 + boundaryTurnResidual G H := by
  have a := boundaryTurn_dependency_test h (ρ₀)
  have b := boundaryTurn_reading_rank h t
  have c := boundaryTurn_graph_size h t
  unfold boundaryTurnResidual
  omega

theorem boundaryTurn_residual_upper (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (a : boundaryTurnResidual G H ≤ 34 + 2 * δ) : m₀ ≤ 550 := by
  have b := boundaryTurn_residual_bound h t
  omega

end Conway99.Correspondence
