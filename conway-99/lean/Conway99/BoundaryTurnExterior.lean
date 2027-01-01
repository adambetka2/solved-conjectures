module

public import Conway99.BoundaryTurnRestriction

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

open Diagonal
local notation "N" => G.neighborFinset
local notation "C" => common G

variable {L J : Finset V} {c d e : V}

local notation "W₀" => boundaryTurnInner G H
local notation "Π₀" => boundaryTurnPerimeters G

local notation "P₁" => boundaryTurnPatch G H
local notation "M₀" => boundaryTurnMiddle G H
local notation "b₀" => boundaryTurnValue G H
local notation "μ₀" => boundaryTurnMateMap G H
local notation "K₀" => boundaryTurnDependencies G H
local notation "B₀" => Submodule.map (boundaryTurnPerimeters G) (boundaryTurnPatch G H)

local notation "F₀" => fringeLabels G H
local notation "L₀" => outerLabels G H
local notation "A₀" => across G

local notation "r₁" => boundaryTurnCrossings G H
local notation "r₂" => boundaryTurnOrdered G H
local notation "D₀" => boundaryTurnRepeats G H
local notation "Y₀" => boundaryTurnOutside G H
local notation "F₁" => boundaryTurnExteriorPairs G H
local notation "F₂" => boundaryTurnExterior G H
local notation "R₀" => boundaryTurnRestriction G H

noncomputable def boundaryTurnExteriorMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  (boundaryTurnRestriction G H).comp ((bracket G).comp (boundaryTurnEmbedding G H))

local notation "F₃" => boundaryTurnExteriorMap G H

noncomputable def boundaryTurnExteriorKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  boundaryTurnDependencies G H ⊓ LinearMap.ker (boundaryTurnExteriorMap G H)

local notation "Z₁" => boundaryTurnExteriorKernel G H

theorem boundaryTurn_exterior_kernel (h : G.IsSRGWith 99 14 1 2) (w : ↥(Z₀) → 𝔽) :
    w ∈ Z₁ ↔ (T) ((ι₀) w) = 0 ∧ ∀ z ∈ F₁, D ((ι₀) w) z.1 z.2 = 0 := by
  have a : (ι₀) w ∈ S := boundaryTurn_embedded h (LinearMap.mem_range_self _ _)
  change ((T) ((ι₀) w) = 0 ∧ (R₀) (D ((ι₀) w)) = 0) ↔ _
  exact and_congr_right fun v => boundaryTurn_restriction_zero h ((boundaryTurn_bracket h a).mp v)

theorem boundaryTurn_exterior_split (h : G.IsSRGWith 99 14 1 2)
    {w : ↥(Z₀) → 𝔽} (e : w ∈ Z₁) :
    ∃ M B : Matrix V V 𝔽, M ∈ I₂ ∧ B ∈ C₂ ∧
      (R₀) M = 0 ∧ (R₀) B = 0 ∧ M + B = (ι₀) w := by
  let X := (ι₀) w
  have x : X ∈ S := boundaryTurn_embedded h (LinearMap.mem_range_self _ _)
  have a := (boundaryTurn_bracket h x).mp ((boundaryTurn_exterior_kernel h w).mp e).1
  have z : (R₀) (D X) = 0 := e.2
  have y : (R₀) X = 0 := boundaryTurn_embedded_outer h w
  refine ⟨D X,X + D X,⟨a,LinearMap.mem_ker.mpr ?_⟩,
    ⟨add_mem x a,LinearMap.mem_ker.mpr ?_⟩,z,?_,?_⟩
  · exact sub_eq_zero.mpr (bracket_twice h X)
  · rw [map_add,bracket_twice h,matrix_same]
  · rw [map_add,y,z,add_zero]
  · rw [add_left_comm,matrix_same,add_zero]

theorem boundaryTurn_exterior_cost (h : G.IsSRGWith 99 14 1 2) :
    2 * m₀ + 2 * δ + (Z₀).card ≤ 1968 + (F₂).card + finrank 𝔽 (Z₁) := by
  have l := boundaryTurn_dependency_test h (F₃)
  have r := Submodule.finrank_le (LinearMap.range (F₃))
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at r
  unfold boundaryTurnExteriorKernel
  omega

theorem boundaryTurn_exterior_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    16 * m₀ + 16 * δ + 7 * r₂ ≤ 7464 + 8 * finrank 𝔽 (Z₁) := by
  have a := boundaryTurn_active_crossing h t
  have b := boundaryTurn_exterior_count h t
  have c := boundaryTurn_exterior_cost (H := H) h
  omega

theorem boundaryTurn_exterior_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    (8 * finrank 𝔽 (Z₁) ≤ 1351 + 16 * δ + 7 * r₂ → m₀ ≤ 550) ∧
    (8 * finrank 𝔽 (Z₁) + 265 ≤ 16 * δ + 7 * r₂ → m₀ < 450) ∧
    (551 ≤ m₀ → 1352 + 16 * δ + 7 * r₂ ≤ 8 * finrank 𝔽 (Z₁)) := by
  have a := boundaryTurn_exterior_bound h t
  omega

end Conway99.Correspondence
