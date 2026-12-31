module

public import Conway99.SquareSyzygyRimDegree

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
theorem SquareSyzygyTheta.surplus_apart (h : ((R₀) x z).card = 2)
    (m : w ∈ (R₀) x z) (n : a ∈ (R₀) x z) : ¬ B.Adj w a := by
  intro e
  have p := t.surplus_layer r m
  have q := t.surplus_layer r n
  have v : 0 < ((N₀) w ∩ (R₀) x z).card := card_pos.mpr
    ⟨a,mem_inter.mpr ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e,n⟩⟩
  have u : 0 < ((N₀) a ∩ (R₀) x z).card := card_pos.mpr
    ⟨w,mem_inter.mpr ⟨(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm,m⟩⟩
  have d : Disjoint (((J₀) x z ∪ (R₀) x z) ∩ (L₀) w) (((J₀) x z ∪ (R₀) x z) ∩ (L₀) a) :=
    Disjoint.mono inter_subset_right inter_subset_right (t.long.disjoint r e)
  have f : (((J₀) x z ∪ (R₀) x z) ∩ (L₀) w) ∪ (((J₀) x z ∪ (R₀) x z) ∩ (L₀) a) ⊆ ((J₀) x z ∪ (R₀) x z).erase w := by
    intro b l
    rcases mem_union.mp l with l|l
    · exact mem_erase.mpr ⟨(r.layer_clear (mem_inter.mp l).2).1.symm,(mem_inter.mp l).1⟩
    exact mem_erase.mpr ⟨fun k => (r.layer_clear (mem_inter.mp l).2).2 (k.symm ▸ e.symm),
      (mem_inter.mp l).1⟩
  have b := card_le_card f
  rw [card_union_of_disjoint d,card_erase_of_mem (mem_union_right _ m),t.outer_card r h] at b
  omega

include r t in
theorem SquareSyzygyTheta.surplus_separate (h : ((R₀) x z).card = 2)
    (m : w ∈ (R₀) x z) (n : a ∈ (R₀) x z) (d : w ≠ a) :
    Disjoint ((N₀) w) ((N₀) a) := by
  apply disjoint_left.mpr
  intro b u v
  have y : a ∈ (L₀) w := squareSyzygy_mem_layer.mpr
    ⟨b,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u,
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v).symm,d⟩
  have l : ((N₀) w ∩ (N₀) a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i p j q
    simp only [mem_inter,_root_.SimpleGraph.mem_neighborFinset] at p q
    exact t.long.branch p.1 p.2.symm d q.1 q.2.symm
  have g : Disjoint (((J₀) x z ∪ (R₀) x z) ∩ (L₀) w) ((N₀) w ∪ (N₀) a) := by
    apply disjoint_left.mpr
    intro i p q
    have e := (mem_inter.mp p).2
    simp only [mem_union,_root_.SimpleGraph.mem_neighborFinset] at q
    exact q.elim (r.layer_clear e).2 (t.long.layer y e)
  have f : (((J₀) x z ∪ (R₀) x z) ∩ (L₀) w) ∪ ((N₀) w ∪ (N₀) a) ⊆ ((J₀) x z ∪ (R₀) x z).erase w := by
    intro i p
    rcases mem_union.mp p with k|k
    · exact mem_erase.mpr ⟨(r.layer_clear (mem_inter.mp k).2).1.symm,(mem_inter.mp k).1⟩
    simp only [mem_union,_root_.SimpleGraph.mem_neighborFinset] at k
    rcases k with q|q
    · exact mem_erase.mpr ⟨q.ne.symm,t.surplus_outer r m q⟩
    exact mem_erase.mpr ⟨fun z => t.surplus_apart r h n m (z ▸ q),t.surplus_outer r n q⟩
  have e := card_le_card f
  rw [card_union_of_disjoint g,card_erase_of_mem (mem_union_right _ m),t.outer_card r h,
    t.surplus_layer r m] at e
  have j := card_union_add_card_inter ((N₀) w) ((N₀) a)
  rw [r.degree,r.degree] at j
  omega

end Conway99.Correspondence
