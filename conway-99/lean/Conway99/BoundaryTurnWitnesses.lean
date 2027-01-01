module

public import Conway99.BoundaryTurnParity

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

lemma boundaryTurn_witness_count (h : G.IsSRGWith 99 14 1 2)
    (m : x ∈ L) (e : G.Adj x a)
    (r : ∀ b ∈ J, G.Adj x b ∧ a ≠ b ∧ ¬ G.Adj a b ∧ C a b ⊆ L) :
    J.card + 1 ≤ L.card := by
  let _ : Nonempty V := ⟨x⟩
  have w : ∀ b ∈ J, ∃ y ∈ (L.erase x), y ∈ C a b := by
    intro b n
    obtain ⟨_,u,f,s⟩ := r b n
    have d := Diagonal.two h (mem_across.mpr ⟨u,f⟩)
    obtain ⟨y,z,k⟩ := exists_mem_ne (by omega : 1 < (C a b).card) x
    exact ⟨y,mem_erase.mpr ⟨k,s z⟩,z⟩
  choose! g gf gs using w
  have z : Set.InjOn g J := by
    intro b u c v l
    obtain ⟨y,d,_⟩ := r b u
    obtain ⟨p,q,_⟩ := r c v
    obtain ⟨ga,gb⟩ := mem_common.mp (gs b u)
    have gc := (mem_common.mp (gs c v)).2
    rw [← l] at gc
    exact boundaryTurn_common_unique h (mem_erase.mp (gf b u)).1
      (mem_common.mpr ⟨ga.symm,e⟩) (mem_common.mpr ⟨gb.symm,y⟩)
      (mem_common.mpr ⟨gc.symm,p⟩) d.symm q.symm
  have a := card_le_card_of_injOn g (show Set.MapsTo g J (L.erase x) from gf) z
  have b : 0 < L.card := card_pos.mpr ⟨x,m⟩
  rw [card_erase_of_mem m] at a
  omega

lemma boundaryTurn_witness_cross (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (l : BoundaryTurnLinked G H i j L)
    (u : p ∈ L) (f : a ∈ C i p) (b : V) (g : b ∈ C j p) :
    G.Adj p b ∧ a ≠ b ∧ ¬ G.Adj a b ∧ C a b ⊆ L ∩ N a := by
  have y := boundaryTurn_cross_far h t m n d l u f g
  exact ⟨(mem_common.mp g).2,boundaryTurn_wing_ne h t m n d (l.1 u) f g,y,
    fun _ e => mem_inter.mpr ⟨l.2 p u a f b g y e,
      (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_common.mp e).1⟩⟩

lemma boundaryTurn_degree_three (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (l : BoundaryTurnLinked G H i j L)
    (u : p ∈ L) (f : a ∈ C i p) : 3 ≤ (L ∩ N a).card := by
  have z : p ∈ L ∩ N a :=
    mem_inter.mpr ⟨u,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_common.mp f).2.symm⟩
  have b := boundaryTurn_witness_count h z (mem_common.mp f).2
    (boundaryTurn_witness_cross h t m n d l u f)
  rwa [boundaryTurn_wing_size h n (l.1 u)] at b

lemma boundaryTurn_degree_five (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (o : k ∈ H) (d : i ≠ j) (y : i ≠ k) (v : j ≠ k)
    (l : BoundaryTurnLinked G H i j L) (r : BoundaryTurnLinked G H i k L)
    (u : p ∈ L) (f : a ∈ C i p) : 5 ≤ (L ∩ N a).card := by
  have z : p ∈ L ∩ N a :=
    mem_inter.mpr ⟨u,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_common.mp f).2.symm⟩
  have b := boundaryTurn_witness_count (J := C j p ∪ C k p) h z (mem_common.mp f).2
    (fun b e => (mem_union.mp e).elim (boundaryTurn_witness_cross h t m n d l u f b)
      (boundaryTurn_witness_cross h t m o y r u f b))
  have g : Disjoint (C j p) (C k p) := disjoint_left.mpr fun _ w s =>
    boundaryTurn_wing_ne h t n o v (l.1 u) w s rfl
  rwa [card_union_of_disjoint g,boundaryTurn_wing_size h n (l.1 u),
    boundaryTurn_wing_size h o (l.1 u)] at b

end Conway99.Correspondence
