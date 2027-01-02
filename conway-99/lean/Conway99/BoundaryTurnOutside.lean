module

public import Conway99.BoundaryTurnIncidences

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

def boundaryTurnOutside (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (p : V) :=
  (outerPoints G H ∩ across G p).filter fun q => common G p q ⊆ outerPoints G H

local notation "Y₀" => boundaryTurnOutside G H

lemma boundaryTurn_outer_credit (h : G.IsSRGWith 99 14 1 2)
    (w : q ∈ A₀ p) :
    (F₀ p ∩ N q).card + (if C p q ⊆ O then 1 else 0) ≤
      1 + (if C p q ⊆ F₀ p then 1 else 0) := by
  have l := boundaryTurn_parent_subset (G := G) (H := H) p q
  have y := Diagonal.two h w
  by_cases e : C p q ⊆ O
  · have z : F₀ p ∩ N q = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x m => ?_
      exact disjoint_left.mp (outer_disjoint : Disjoint O U) (e (l m))
        (mem_inter.mp (mem_inter.mp m).1).1
    rw [z,card_empty,ite_eq_left e]
    omega
  rw [ite_eq_right e]
  have z := card_le_card l
  by_cases r : C p q ⊆ F₀ p
  · rw [ite_eq_left r]
    omega
  have a : (F₀ p ∩ N q).card < (C p q).card := by
    by_contra! a
    have d := eq_of_subset_of_card_le l a
    exact r (d ▸ inter_subset_left)
  omega

theorem boundaryTurn_outside_count (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) : 2 * (Y₀ p).card + 3 * r₁ p ≤ 30 := by
  have a := boundaryTurn_seen_count h t u
  have b := boundaryTurn_repeat_count h t u
  have c := sum_le_sum (s := O ∩ A₀ p)
    (fun q w => boundaryTurn_outer_credit (H := H) h (mem_inter.mp w).2)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,sum_const,
    smul_eq_mul,boundaryTurn_outer_far_count h t u] at c
  unfold boundaryTurnOutside
  unfold boundaryTurnRepeats at b
  omega

theorem boundaryTurn_outside_sum (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    2 * (∑ p ∈ O, (Y₀ p).card) + 3 * r₂ ≤ 1800 := by
  have c := sum_le_sum fun _ m => boundaryTurn_outside_count h t m
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,outer_size h t] at c
  exact c

end Conway99.Correspondence
