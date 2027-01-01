module

public import Conway99.BoundaryTurnSamples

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

lemma boundaryTurn_wing_size (h : G.IsSRGWith 99 14 1 2) (m : i ∈ H) (o : p ∈ O) :
    (C i p).card = 2 := by
  obtain ⟨n,d⟩ := outer_mem.mp o
  exact Diagonal.two h (mem_across.mpr ⟨fun e => n (e ▸ m),fun e => d i m e.symm⟩)

lemma boundaryTurn_wing_member (m : i ∈ H) (o : p ∈ O) (f : a ∈ C i p) :
    a ∈ U := by
  obtain ⟨x,y⟩ := mem_common.mp f
  exact fringe_mem.mpr ⟨fun e => (outer_mem.mp o).2 a e y,i,m,x.symm⟩

lemma boundaryTurn_center_unique (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (u : a ∈ U) (x : G.Adj i a) (y : G.Adj j a) : i = j := by
  by_contra v
  obtain ⟨k,w,d,e⟩ : ∃ k ∈ H, k ≠ i ∧ k ≠ j := by
    by_contra! r
    have s : H ⊆ {i,j} := by
      intro b l
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (r b l)
    have z := (card_le_card s).trans card_le_two
    rw [t.2] at z
    omega
  have b : a ∈ C i j := mem_common.mpr ⟨x,y⟩
  rw [triangle_common_set h (t.1 m n v) (t.1 m w d.symm) (t.1 n w e.symm),
    mem_singleton] at b
  exact (fringe_mem.mp u).1 (b.symm ▸ w)

lemma boundaryTurn_wing_ne (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (o : p ∈ O) (f : a ∈ C i p)
    (g : b ∈ C j p) : a ≠ b := by
  rintro rfl
  exact d (boundaryTurn_center_unique h t m n (boundaryTurn_wing_member m o f)
    (mem_common.mp f).1 (mem_common.mp g).1)

lemma boundaryTurn_common_unique (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y)
    (f : a ∈ C x y) (g : b ∈ C x y) (u : c ∈ C x y) (d : b ≠ a) (e : c ≠ a) :
    b = c := by
  have l : (C x y).card ≤ 2 := by
    by_cases v : G.Adj x y
    · rw [Diagonal.one h v]
      omega
    exact (Diagonal.two h (mem_across.mpr ⟨n,v⟩)).le
  have r : ((C x y).erase a).card ≤ 1 := by rw [card_erase_of_mem f]; omega
  exact card_le_one_iff.mp r (mem_erase.mpr ⟨d,g⟩) (mem_erase.mpr ⟨e,u⟩)

lemma boundaryTurn_wing_match (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (o : p ∈ O) (f : a ∈ C i p)
    (g : b ∈ C j p) (e : G.Adj a b) {q : V} (u : q ∈ O) (r : c ∈ C j q)
    (z : G.Adj a c) : b = c := by
  have ai : a ∉ H := (fringe_mem.mp (boundaryTurn_wing_member m o f)).1
  have bi : b ∉ H := (fringe_mem.mp (boundaryTurn_wing_member n o g)).1
  have ci : c ∉ H := (fringe_mem.mp (boundaryTurn_wing_member n u r)).1
  exact boundaryTurn_common_unique h (show j ≠ a from fun w => ai (w ▸ n))
    (mem_common.mpr ⟨t.1 n m d.symm,(mem_common.mp f).1.symm⟩)
    (mem_common.mpr ⟨(mem_common.mp g).1,e⟩) (mem_common.mpr ⟨(mem_common.mp r).1,z⟩)
    (fun w => bi (w.symm ▸ m)) (fun w => ci (w.symm ▸ m))

def BoundaryTurnLinked (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (i j : V) (L : Finset V) : Prop :=
  L ⊆ outerPoints G H ∧ ∀ p ∈ L, ∀ a ∈ common G i p, ∀ b ∈ common G j p,
    ¬ G.Adj a b → common G a b ⊆ L

end Conway99.Correspondence
