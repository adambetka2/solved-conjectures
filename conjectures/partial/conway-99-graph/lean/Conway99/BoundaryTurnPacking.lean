module

public import Conway99.BoundaryTurnWitnesses
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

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

lemma boundaryTurn_link_size (h : G.IsSRGWith 99 14 1 2) (m : i ∈ H)
    (w : L ⊆ O) (u : L.Nonempty) {d : ℕ}
    (l : ∀ ⦃p⦄, p ∈ L → ∀ ⦃a⦄, a ∈ C i p → d ≤ (L ∩ N a).card) :
    (d + 1) * d ≤ L.card * 2 := by
  let B := L.biUnion (C i)
  have f : ∀ a ∈ B, G.Adj i a ∧ d ≤ (L ∩ N a).card := by
    intro a v
    obtain ⟨p,z,e⟩ := mem_biUnion.mp v
    exact ⟨(mem_common.mp e).1,l z e⟩
  have b : d + 1 ≤ B.card := by
    obtain ⟨p,hp⟩ := u
    obtain ⟨a,r⟩ := card_pos.mp (by rw [boundaryTurn_wing_size h m (w hp)]; decide :
      0 < (C i p).card)
    have v : a ∈ B := mem_biUnion.mpr ⟨p,hp,r⟩
    refine le_trans (Nat.add_le_add_right (f a v).2 1)
      (boundaryTurn_witness_count h v (f a v).1.symm ?_)
    intro q g
    obtain ⟨e,z⟩ := mem_inter.mp g
    obtain ⟨n,y⟩ := outer_mem.mp (w e)
    exact ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp z,
      fun c => n (c ▸ m),fun c => y i m c.symm,fun _ t => mem_biUnion.mpr ⟨q,e,t⟩⟩
  have s (a : V) (_ : a ∈ B) : bipartiteAbove G.Adj L a = L ∩ N a := by
    ext x
    simp [bipartiteAbove]
  have z (p : V) (v : p ∈ L) : (bipartiteBelow G.Adj B p).card ≤ 2 := by
    rw [← boundaryTurn_wing_size h m (w v)]
    apply card_le_card
    intro a r
    obtain ⟨e,u⟩ := mem_filter.mp r
    exact mem_common.mpr ⟨(f a e).1,u.symm⟩
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := L) G.Adj
  rw [sum_congr rfl (fun a v => congrArg card (s a v))] at e
  calc
    _ ≤ B.card * d := Nat.mul_le_mul_right d b
    _ = ∑ _ ∈ B, d := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ B, (L ∩ N a).card := sum_le_sum fun a v => (f a v).2
    _ = _ := e
    _ ≤ ∑ _ ∈ L, 2 := sum_le_sum z
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem boundaryTurn_link_six (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) (l : BoundaryTurnLinked G H i j L)
    (u : L.Nonempty) : 6 ≤ L.card := by
  have s := boundaryTurn_link_size h m l.1 u (d := 3)
    (fun _ z _ w => boundaryTurn_degree_three h t m n d l z w)
  omega

theorem boundaryTurn_link_fifteen (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (o : k ∈ H) (d : i ≠ j) (y : i ≠ k) (v : j ≠ k)
    (l : BoundaryTurnLinked G H i j L) (r : BoundaryTurnLinked G H i k L)
    (u : L.Nonempty) : 15 ≤ L.card := by
  have s := boundaryTurn_link_size h m l.1 u (d := 5)
    (fun _ z _ w => boundaryTurn_degree_five h t m n o d y v l r z w)
  omega

end Conway99.Correspondence
