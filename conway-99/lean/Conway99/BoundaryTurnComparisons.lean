module

public import Conway99.BoundaryTurnFibers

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

def BoundaryTurnCoherent (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (i j : V) (E : Submodule 𝔽 (V → 𝔽)) : Prop :=
  (∀ f ∈ E, ∀ q ∉ outerPoints G H, f q = 0) ∧
  ∀ f ∈ E, ∀ p ∈ outerPoints G H, ∀ a ∈ common G i p, ∀ b ∈ common G j p,
    ¬ G.Adj a b → ∀ q ∈ common G a b, f q = f p

variable {E : Submodule 𝔽 (V → 𝔽)}

lemma boundaryTurn_fiber_linked (c : BoundaryTurnCoherent G H i j E)
    (d : ∃ f ∈ E, f p ≠ 0) : BoundaryTurnLinked G H i j (boundaryTurnFiber (O) E p) := by
  refine ⟨fun _ a => ((boundaryTurn_fiber_mem E).mp a).1,?_⟩
  intro q w a e b r y z u
  obtain ⟨n,l⟩ := (boundaryTurn_fiber_mem E).mp w
  have v (g : V → 𝔽) (m : g ∈ E) : g z = g p :=
    (c.2 g m q n a e b r y z u).trans (l g m)
  refine (boundaryTurn_fiber_mem E).mpr ⟨?_,v⟩
  obtain ⟨f,m,k⟩ := d
  exact by_contra fun t => k ((v f m).symm.trans (c.1 f m z t))

theorem boundaryTurn_comparison_ten (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (c : BoundaryTurnCoherent G H i j E) :
    finrank 𝔽 E ≤ 10 := by
  have a : ∀ p ∈ O, (∃ f ∈ E, f p ≠ 0) → 6 ≤ (boundaryTurnFiber (O) E p).card := by
    intro p u w
    exact boundaryTurn_link_six h t m n d (boundaryTurn_fiber_linked c w)
      ⟨p,(boundaryTurn_fiber_mem E).mpr ⟨u,fun _ _ => rfl⟩⟩
  have l := boundaryTurn_fiber_rank E c.1 a
  rw [outer_size h t] at l
  omega

theorem boundaryTurn_comparison_four (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (o : k ∈ H) (d : i ≠ j) (y : i ≠ k) (v : j ≠ k)
    (c : BoundaryTurnCoherent G H i j E) (l : BoundaryTurnCoherent G H i k E) :
    finrank 𝔽 E ≤ 4 := by
  have a : ∀ p ∈ O, (∃ f ∈ E, f p ≠ 0) → 15 ≤ (boundaryTurnFiber (O) E p).card := by
    intro p u w
    exact boundaryTurn_link_fifteen h t m n o d y v (boundaryTurn_fiber_linked c w)
      (boundaryTurn_fiber_linked l w) ⟨p,(boundaryTurn_fiber_mem E).mpr ⟨u,fun _ _ => rfl⟩⟩
  have b := boundaryTurn_fiber_rank E c.1 a
  rw [outer_size h t] at b
  omega

end Conway99.Correspondence
