module

public import Conway99.BoundaryTurnPerimeters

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

lemma boundaryTurn_inner_degree (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : a ∈ U) : (W₀ ∩ N a).card ≤ 4 := by
  obtain ⟨n,i,w,e⟩ := fringe_mem.mp u
  let f := fun j => (C a j).erase i
  have v (j : V) (m : j ∈ H) : (f j).card ≤ 1 := by
    by_cases c : j = i
    · subst j
      exact card_erase_le.trans (Diagonal.one h e).le
    have d : i ∈ C a j := mem_common.mpr ⟨e,t.1 m w c⟩
    have l : ¬ G.Adj a j :=
      fun r => c (boundaryTurn_center_unique h t m w u r.symm e.symm)
    have z := Diagonal.two h (mem_across.mpr ⟨show a ≠ j from fun y => n (y.symm ▸ m),l⟩)
    unfold f
    rw [card_erase_of_mem d,z]
  have s : W₀ ∩ N a ⊆ insert i (H.biUnion f) := by
    intro b m
    obtain ⟨r,k⟩ := mem_inter.mp m
    have y := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k
    rw [mem_insert]
    by_cases l : b = i
    · exact Or.inl l
    rcases mem_union.mp r with p|p
    · exact Or.inl (boundaryTurn_center_unique h t p w u y.symm e.symm)
    obtain ⟨_,j,x,z⟩ := fringe_mem.mp p
    exact Or.inr (mem_biUnion.mpr ⟨j,x,mem_erase.mpr ⟨l,mem_common.mpr ⟨y,z.symm⟩⟩⟩)
  have a₀ := (card_le_card s).trans (card_insert_le _ _)
  have b₁ := (card_biUnion_le (s := H) (t := f)).trans (sum_le_sum v)
  rw [sum_const,smul_eq_mul,t.2] at b₁
  omega

theorem boundaryTurn_children (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : a ∈ U) : 10 ≤ (L₀ a).card := by
  have r : W₀ ∩ N a ∪ L₀ a = N a := by
    ext x
    simp only [mem_union,mem_inter,boundaryTurn_inner,outerLabels]
    tauto
  have z := card_union_le (W₀ ∩ N a) (L₀ a)
  rw [r,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq] at z
  have d := boundaryTurn_inner_degree h t u
  omega

lemma boundaryTurn_outer_far_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) : (O ∩ A₀ p).card = 51 := by
  have r : O ∩ A₀ p = ((O) \ L₀ p).erase p := by
    ext x
    simp only [mem_inter,mem_across,mem_erase,mem_sdiff,outerLabels,
      _root_.SimpleGraph.mem_neighborFinset,ne_eq]
    rw [eq_comm (a := p)]
    tauto
  have y : p ∈ (O) \ L₀ p := mem_sdiff.mpr ⟨u,by simp [outerLabels]⟩
  have l : L₀ p ⊆ O := inter_subset_left
  rw [r,card_erase_of_mem y,card_sdiff_of_subset l,outer_label_size h t u,outer_size h t]

end Conway99.Correspondence
