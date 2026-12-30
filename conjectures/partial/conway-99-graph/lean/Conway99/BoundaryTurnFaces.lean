module

public import Conway99.BoundaryTurnOutside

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

def boundaryTurnExteriorPairs (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) := (separated G).filter fun z => corners G z ⊆ outerPoints G H

def boundaryTurnExterior (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) := (boundaryTurnExteriorPairs G H).image (corners G)

local notation "F₁" => boundaryTurnExteriorPairs G H
local notation "F₂" => boundaryTurnExterior G H

lemma boundaryTurn_exterior_pair :
    (p,q) ∈ F₁ ↔ p ∈ O ∧ q ∈ Y₀ p := by
  simp only [boundaryTurnExteriorPairs,separated,mem_filter,mem_univ,true_and,corners,
    union_subset_iff,insert_subset_iff,singleton_subset_iff,boundaryTurnOutside,mem_inter]
  tauto

lemma boundaryTurn_exterior_pairs :
    (F₁).card = ∑ p ∈ O, (Y₀ p).card := by
  have v : Set.MapsTo Prod.fst (F₁ : Set (V × V)) (O : Set V) :=
    fun _ m => (boundaryTurn_exterior_pair.mp m).1
  rw [card_eq_sum_card_fiberwise v]
  refine sum_congr rfl fun p u => ?_
  have e : (F₁).filter (fun z => z.1 = p) = (Y₀ p).image (Prod.mk p) := by
    ext ⟨x,y⟩
    rw [mem_filter,boundaryTurn_exterior_pair,mem_image]
    constructor
    · rintro ⟨⟨_,w⟩,rfl⟩
      exact ⟨y,w,rfl⟩
    rintro ⟨z,m,d⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
    exact ⟨⟨u,m⟩,rfl⟩
  rw [e,card_image_of_injective _ (fun _ _ d => (Prod.mk.inj d).2)]

lemma boundaryTurn_exterior_four (h : G.IsSRGWith 99 14 1 2)
    {s : Finset V} (m : s ∈ F₂) :
    ((F₁).filter fun z => corners G z = s).card = 4 := by
  obtain ⟨⟨x,y⟩,w,rfl⟩ := mem_image.mp m
  obtain ⟨v,u⟩ := mem_filter.mp w
  have e : (F₁).filter (fun z => corners G z = corners G (x,y)) =
      (separated G).filter (fun z => corners G z = corners G (x,y)) := by
    ext z
    simp only [boundaryTurnExteriorPairs,mem_filter]
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,by rw [b]; exact u⟩,b⟩⟩
  obtain ⟨a,b,r⟩ := corner_circuit h v
  have q : circuit G x a y b := r
  rw [e,corner_pairs h q]
  simp [q.1,q.2.1,q.2.2.1.ne,q.2.2.2.1.ne.symm,q.2.2.2.2.1.ne,
    q.2.2.2.2.2.ne.symm]

theorem boundaryTurn_exterior_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    8 * (F₂).card + 3 * r₂ ≤ 1800 := by
  have v : Set.MapsTo (corners G) (F₁ : Set (V × V)) (F₂ : Set (Finset V)) :=
    fun _ m => mem_image_of_mem _ m
  have a := boundaryTurn_outside_sum h t
  rw [← boundaryTurn_exterior_pairs,card_eq_sum_card_fiberwise v,
    sum_congr rfl (fun _ m => boundaryTurn_exterior_four h m),sum_const,smul_eq_mul] at a
  omega

end Conway99.Correspondence
