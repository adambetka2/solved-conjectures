module

public import Conway99.BoundaryTurnPartners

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

lemma boundaryTurn_path_pair (h : G.IsSRGWith 99 14 1 2)
    {s : Finset V} (m : s ∈ Z₀) :
    ((P₀).filter (fun t => Q₀ t = s)).card = 2 := by
  obtain ⟨⟨⟨a,p⟩,q⟩,e,rfl⟩ := mem_image.mp m
  obtain ⟨b,w⟩ := boundaryTurn_fourth h e
  let r := if b ∈ O then ((a,b),q) else ((b,q),p)
  apply le_antisymm
  · have l : ((P₀).filter (fun t => Q₀ t = Q₀ ((a,p),q))) ⊆ {((a,p),q),r} := by
      rintro ⟨⟨i,j⟩,k⟩ f
      obtain ⟨u,v⟩ := mem_filter.mp f
      rw [mem_insert,mem_singleton]
      rcases boundaryTurn_opposites h w e u v with a|⟨a,c⟩|⟨a,c⟩
      · exact Or.inl a
      · exact Or.inr (by rw [c]; exact (ite_eq_left a).symm)
      · have d : b ∉ O := fun p => disjoint_left.mp (outer_disjoint : Disjoint O U) p a
        exact Or.inr (by rw [c]; exact (ite_eq_right d).symm)
    exact (card_le_card l).trans card_le_two
  obtain ⟨f,l,d,z⟩ := boundaryTurn_other h w e
  have n : {f,((a,p),q)} ⊆ ((P₀).filter (fun t => Q₀ t = Q₀ ((a,p),q))) := by
    intro x g
    rcases mem_insert.mp g with rfl|g
    · exact mem_filter.mpr ⟨l,z⟩
    rw [mem_singleton.mp g]
    exact mem_filter.mpr ⟨e,rfl⟩
  have j := card_le_card n
  rwa [card_pair d] at j

lemma boundaryTurn_paths_twice (h : G.IsSRGWith 99 14 1 2) :
    (P₀).card = 2 * (Z₀).card := by
  have a : Set.MapsTo (Q₀) (P₀ : Set ((V × V) × V)) (Z₀ : Set (Finset V)) :=
    fun _ m => mem_image_of_mem _ m
  rw [card_eq_sum_card_fiberwise a,sum_congr rfl (fun _ m => boundaryTurn_path_pair h m),
    sum_const,smul_eq_mul,mul_comm]

theorem boundaryTurn_graph_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    1260 ≤ (Z₀).card := by
  have a := boundaryTurn_path_count h t
  rw [boundaryTurn_paths_twice h] at a
  omega

lemma boundaryTurn_zero_charge (h : G.IsSRGWith 99 14 1 2)
    (w : Finset V → 𝔽) : ∑ p ∈ P₀, w (Q₀ p) = 0 := by
  have m : ∀ i ∈ P₀, Q₀ i ∈ Z₀ := fun _ n => mem_image_of_mem _ n
  rw [← sum_fiberwise_of_maps_to m]
  refine sum_eq_zero fun s n => ?_
  rw [sum_congr rfl (g := fun _ => w s) (fun _ d => congrArg w (mem_filter.mp d).2),
    sum_const,boundaryTurn_path_pair h n,two_smul,two_same]

end Conway99.Correspondence
