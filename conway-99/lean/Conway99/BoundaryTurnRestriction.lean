module

public import Conway99.BoundaryTurnFaces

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

noncomputable def boundaryTurnRepresentative (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (s : ↥(boundaryTurnExterior G H)) : V × V :=
  Classical.choose (mem_image.mp s.property)

noncomputable def boundaryTurnRestriction (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Matrix V V 𝔽 →ₗ[𝔽] (↥(boundaryTurnExterior G H) → 𝔽) where
  toFun X s := X (boundaryTurnRepresentative G H s).1 (boundaryTurnRepresentative G H s).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "R₀" => boundaryTurnRestriction G H

lemma boundaryTurn_representative (s : ↥(F₂)) :
    boundaryTurnRepresentative G H s ∈ F₁ ∧ corners G (boundaryTurnRepresentative G H s) = s :=
  Classical.choose_spec (mem_image.mp s.property)

lemma boundaryTurn_restriction_entry (h : G.IsSRGWith 99 14 1 2)
    (e : X ∈ S) {z : V × V} (u : z ∈ F₁) :
    (R₀) X ⟨corners G z,mem_image_of_mem _ u⟩ = X z.1 z.2 := by
  obtain ⟨x,y⟩ := z
  let s : ↥(F₂) := ⟨corners G (x,y),mem_image_of_mem _ u⟩
  let b := boundaryTurnRepresentative G H s
  obtain ⟨k,c⟩ := boundaryTurn_representative s
  obtain ⟨a,d,q⟩ := corner_circuit h (mem_filter.mp u).1
  have v : b ∈ (separated G).filter (fun z => corners G z = corners G (x,y)) :=
    mem_filter.mpr ⟨(mem_filter.mp k).1,c⟩
  rw [corner_pairs h q,mem_insert,mem_insert,mem_insert,mem_singleton] at v
  change X b.1 b.2 = X x y
  rcases v with v|v|v|v <;> rw [v]
  · exact e.1 y x
  · exact (e.2.2.2 x a y d q).symm
  · exact (e.1 d a).trans (e.2.2.2 x a y d q).symm

theorem boundaryTurn_restriction_zero (h : G.IsSRGWith 99 14 1 2) (e : X ∈ S) :
    (R₀) X = 0 ↔ ∀ z ∈ F₁, X z.1 z.2 = 0 := by
  constructor
  · intro l z u
    rw [← boundaryTurn_restriction_entry h e u,l]
    rfl
  intro l
  funext s
  exact l _ (boundaryTurn_representative s).1

lemma boundaryTurn_embedded_outer (h : G.IsSRGWith 99 14 1 2) (w : ↥(Z₀) → 𝔽) :
    (R₀) ((ι₀) w) = 0 := by
  rw [boundaryTurn_restriction_zero h (boundaryTurn_embedded h (LinearMap.mem_range_self _ _))]
  intro z f
  obtain ⟨l,u⟩ := mem_filter.mp f
  rw [boundaryTurn_read_diagonal w l]
  refine dite_eq_right fun e => ?_
  obtain ⟨⟨⟨a,p⟩,q⟩,m,d⟩ := mem_image.mp e
  have y : a ∈ corners G z := by
    rw [← d]
    simp [boundaryTurnFace,corners]
  exact disjoint_left.mp (outer_disjoint : Disjoint O U) (u y) (boundaryTurn_path.mp m).1.2.1

end Conway99.Correspondence
