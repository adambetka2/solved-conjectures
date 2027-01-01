module

public import Conway99.SquareSyzygyRimSeparation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (t : SquareSyzygyTheta B x z)
local notation "U₀" => squareSyzygyThetaSide B
local notation "H₀" => squareSyzygyCore B
local notation "J₀" => squareSyzygyRim B
local notation "R₀" => squareSyzygySurplus B

variable (h₂ : (squareSyzygySurplus B x z).card = 2)

include r t h₂ in
lemma SquareSyzygyTheta.rim_neighbors (m : w ∈ (R₀) x z) : (N₀) w ⊆ (J₀) x z := by
  intro i l
  have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp l
  exact (mem_union.mp (t.surplus_outer r m e)).resolve_right fun q => t.surplus_apart r h₂ m q e

include r t h₂ in
theorem SquareSyzygyTheta.rim_partition (m : w ∈ (R₀) x z) (n : a ∈ (R₀) x z)
    (d : w ≠ a) : (N₀) w ∪ (N₀) a = (J₀) x z := by
  apply eq_of_subset_of_card_le (union_subset (t.rim_neighbors r h₂ m) (t.rim_neighbors r h₂ n))
  rw [card_union_of_disjoint (t.surplus_separate r h₂ m n d),r.degree,r.degree,t.rim_card r]

include r t h₂ in
lemma SquareSyzygyTheta.surplus_next (p : u ∈ (J₀) x z) :
    ∃ w ∈ (R₀) x z, B.Adj w u := by
  obtain ⟨i,j,d,l⟩ := card_eq_two.mp h₂
  have m : i ∈ (R₀) x z := by rw [l]; simp
  have n : j ∈ (R₀) x z := by rw [l]; simp
  rw [← t.rim_partition r h₂ m n d,mem_union,_root_.SimpleGraph.mem_neighborFinset,
    _root_.SimpleGraph.mem_neighborFinset] at p
  exact p.elim (fun q => ⟨i,m,q⟩) (fun q => ⟨j,n,q⟩)

include r t h₂ in
lemma SquareSyzygyTheta.rim_link (m : w ∈ (R₀) x z) (p : B.Adj w u) :
    ∃ i ∈ (J₀) x z, B.Adj u i := by
  have l := t.rim_neighbors r h₂ m ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p)
  obtain ⟨i,a,b⟩ := exists_mem_ne (show 1 < (((J₀) x z ∪ (R₀) x z) ∩ (N₀) u).card by
    rw [t.rim_degree r l]; decide) w
  have v := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp a).2
  refine ⟨i,(mem_union.mp (mem_inter.mp a).1).resolve_right (fun k => ?_),v⟩
  exact disjoint_left.mp (t.surplus_separate r h₂ k m b)
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr v.symm)
    ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p)

end Conway99.Correspondence
