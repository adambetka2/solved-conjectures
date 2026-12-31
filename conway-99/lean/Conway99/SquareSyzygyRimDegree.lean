module

public import Conway99.SquareSyzygyThetaRim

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

include r t in
lemma SquareSyzygyTheta.side_stem (m : u ∈ (U₀) x z) :
    ∃ a, B.Adj x a ∧ B.Adj a u ∧ ((J₀) x z ∪ (R₀) x z) ∩ (N₀) u = ((N₀) u).erase a := by
  obtain ⟨a,p,q,n⟩ := squareSyzygy_mem_layer.mp (squareSyzygy_mem_side.mp m).1
  refine ⟨a,p,q,?_⟩
  ext i
  rw [mem_inter,mem_erase,t.outer r,_root_.SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨v,e⟩
    exact ⟨fun l => v (squareSyzygy_mem_core.mpr (.inl (.inr (l.symm ▸ p)))),e⟩
  rintro ⟨v,e⟩
  exact ⟨fun l => v (t.long.branch (t.stem r m e.symm l) e.symm n p q),e⟩

include r t in
lemma SquareSyzygyTheta.side_degree (m : u ∈ (U₀) x z) : (((J₀) x z ∪ (R₀) x z) ∩ (N₀) u).card = 2 := by
  obtain ⟨a,_,q,l⟩ := t.side_stem r m
  rw [l,card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr q.symm),r.degree]

include r t in
lemma SquareSyzygyTheta.rim_degree (m : u ∈ (J₀) x z) : (((J₀) x z ∪ (R₀) x z) ∩ (N₀) u).card = 2 := by
  rcases mem_union.mp m with a|a
  · exact t.side_degree r a
  rw [squareSyzygy_rim_swap,squareSyzygy_surplus_swap]
  exact t.flip.side_degree r a

include r t in
lemma SquareSyzygyTheta.outer_card (h : ((R₀) x z).card = 2) : ((J₀) x z ∪ (R₀) x z).card = 8 := by
  have v : Disjoint ((J₀) x z) ((R₀) x z) :=
    disjoint_right.mpr fun _ m => (squareSyzygy_mem_surplus.mp m).2
  rw [card_union_of_disjoint v,t.rim_card r,h]

include r t in
lemma SquareSyzygyTheta.outer_count (m : a ∈ ((J₀) x z ∪ (R₀) x z)) :
    (((J₀) x z ∪ (R₀) x z) ∩ (N₀) a).card = 2 + (if a ∈ (R₀) x z then 1 else 0) := by
  split
  next v =>
    have u : (N₀) a ⊆ ((J₀) x z ∪ (R₀) x z) := fun i k =>
      t.surplus_outer r v ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
    rw [inter_eq_right.mpr u,r.degree]
  next v =>
    rw [t.rim_degree r ((mem_union.mp m).resolve_right v)]

include r t in
lemma SquareSyzygyTheta.surplus_layer (m : w ∈ (R₀) x z) :
    (((J₀) x z ∪ (R₀) x z) ∩ (L₀) w).card = 3 + ((N₀) w ∩ (R₀) x z).card := by
  let D (a : W) := (((J₀) x z ∪ (R₀) x z) ∩ (N₀) a).erase w
  have k : ((J₀) x z ∪ (R₀) x z) ∩ (L₀) w = ((N₀) w).biUnion D := by
    ext b
    simp only [mem_inter,squareSyzygy_mem_layer,mem_biUnion,D,mem_erase,
      _root_.SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨q,a,l,p,n⟩ => ⟨a,l,n.symm,q,p⟩,fun ⟨a,l,n,q,p⟩ => ⟨q,a,l,p,n.symm⟩⟩
  have v : (↑((N₀) w) : Set W).PairwiseDisjoint D := by
    intro a n b l e
    apply disjoint_left.mpr
    intro i p q
    exact e (t.long.branch ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp p).2).2)
      (mem_erase.mp p).1.symm ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp l)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp q).2).2))
  rw [k,card_biUnion v]
  have e (a : W) (u : a ∈ (N₀) w) : (D a).card = 1 + if a ∈ (R₀) x z then 1 else 0 := by
    have d := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u
    have g : w ∈ ((J₀) x z ∪ (R₀) x z) ∩ (N₀) a := mem_inter.mpr
      ⟨mem_union_right _ m,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr d.symm⟩
    rw [show D a = (((J₀) x z ∪ (R₀) x z) ∩ (N₀) a).erase w from rfl,card_erase_of_mem g,
      t.outer_count r (t.surplus_outer r m d)]
    split <;> decide
  rw [sum_congr rfl e,sum_add_distrib,sum_const,sum_boole,filter_mem_eq_inter,r.degree]
  simp

end Conway99.Correspondence
