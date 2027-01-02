module

public import Conway99.BoundaryTurnRepeats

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

lemma boundaryTurn_incident_count (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (L J : Finset V) :
    ∑ a ∈ L, (J ∩ G.neighborFinset a).card = ∑ b ∈ J, (L ∩ G.neighborFinset b).card := by
  have x (a : V) (_ : a ∈ L) :
      (bipartiteAbove G.Adj J a).card = (J ∩ G.neighborFinset a).card := by
    congr 1
    ext b
    simp [bipartiteAbove]
  have y (b : V) (_ : b ∈ J) :
      (bipartiteBelow G.Adj L b).card = (L ∩ G.neighborFinset b).card := by
    congr 1
    ext a
    simp [bipartiteBelow,G.adj_comm a b]
  rw [← sum_congr rfl x,← sum_congr rfl y,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]

lemma boundaryTurn_parent_subset (p q : V) : F₀ p ∩ N q ⊆ C p q :=
  inter_subset_inter inter_subset_right (by rfl)

theorem boundaryTurn_repeat_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) : 2 * (D₀ p).card + r₁ p ≤ 24 := by
  have z (q : V) (m : q ∈ D₀ p) : (F₀ p ∩ N q).card = 2 := by
    obtain ⟨l,w⟩ := mem_filter.mp m
    have d : F₀ p ∩ N q = C p q := Subset.antisymm (boundaryTurn_parent_subset p q)
      fun _ r => mem_inter.mpr ⟨w r,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
        (mem_common.mp r).2⟩
    rw [d,Diagonal.two h (mem_inter.mp l).2]
  have e := sum_le_sum (fun _ x => boundaryTurn_repeats_at h t u x)
  rw [sum_add_distrib,boundaryTurn_incident_count G (F₀ p) (D₀ p),sum_congr rfl z,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,fringe_label_size h t u] at e
  unfold boundaryTurnCrossings
  omega

theorem boundaryTurn_seen_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) : 48 + r₁ p ≤ ∑ q ∈ O ∩ A₀ p, (F₀ p ∩ N q).card := by
  have e := sum_le_sum (fun _ x => boundaryTurn_outer_children h t u x)
  rw [sum_add_distrib,boundaryTurn_incident_count G (F₀ p) (O ∩ A₀ p),
    sum_const,smul_eq_mul,fringe_label_size h t u] at e
  exact e

end Conway99.Correspondence
