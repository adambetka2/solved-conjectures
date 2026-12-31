module

public import Conway99.SquareSyzygyThetaSides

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

def squareSyzygyRim (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :=
  squareSyzygyThetaSide B x z ∪ squareSyzygyThetaSide B z x

def squareSyzygySurplus (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :=
  (squareSyzygyCore B x z ∪ squareSyzygyRim B x z)ᶜ

local notation "J₀" => squareSyzygyRim B
local notation "R₀" => squareSyzygySurplus B

lemma squareSyzygy_rim_swap (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :
    squareSyzygyRim B x z = squareSyzygyRim B z x := union_comm _ _

lemma squareSyzygy_surplus_swap (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :
    squareSyzygySurplus B x z = squareSyzygySurplus B z x := by
  rw [squareSyzygySurplus,squareSyzygySurplus,squareSyzygy_core_swap,squareSyzygy_rim_swap]

lemma squareSyzygy_mem_surplus :
    w ∈ (R₀) x z ↔ w ∉ (H₀) x z ∧ w ∉ (J₀) x z := by
  rw [squareSyzygySurplus,mem_compl,mem_union,not_or]

include r t in
lemma SquareSyzygyTheta.rim_card : ((J₀) x z).card = 6 := by
  rw [squareSyzygyRim,card_union_of_disjoint t.sides_disjoint,t.side_card r,t.flip.side_card r]

include r t in
lemma SquareSyzygyTheta.rim_off (m : u ∈ (J₀) x z) : u ∉ (H₀) x z := by
  rcases mem_union.mp m with q|q
  · exact t.off_core r q
  rw [squareSyzygy_core_swap]
  exact t.flip.off_core r q

include r t in
lemma SquareSyzygyTheta.outer (u : W) : u ∈ (J₀) x z ∪ (R₀) x z ↔ u ∉ (H₀) x z := by
  rw [mem_union,squareSyzygy_mem_surplus]
  exact ⟨fun l => l.elim (t.rim_off r) And.left,fun n => or_iff_not_imp_left.mpr fun m => ⟨n,m⟩⟩

include r t in
theorem SquareSyzygyTheta.surplus_card (n : Fintype.card W < 18) :
    ((R₀) x z).card = 0 ∨ ((R₀) x z).card = 2 := by
  have a : Disjoint ((H₀) x z) ((J₀) x z) := disjoint_right.mpr fun _ m => t.rim_off r m
  have d := B.sum_degrees_eq_twice_card_edges
  have g : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [g,sum_const,card_univ,smul_eq_mul] at d
  rw [squareSyzygySurplus,card_compl,card_union_of_disjoint a,t.rim_card r,t.core_card r]
  omega

lemma squareSyzygy_surplus_far (m : w ∈ (R₀) x z)
    (e : B.Adj w a) : a ≠ x ∧ ¬ B.Adj x a := by
  obtain ⟨u,v⟩ := squareSyzygy_mem_surplus.mp m
  have n : x ≠ w := fun l => u (squareSyzygy_mem_core.mpr (.inl (.inl l.symm)))
  refine ⟨fun l => u (squareSyzygy_mem_core.mpr (.inl (.inr (l ▸ e.symm)))),?_⟩
  intro l
  have d : ¬ B.Adj z w := fun k => u (squareSyzygy_mem_core.mpr (.inr (.inr k)))
  exact v (mem_union_left _ (squareSyzygy_mem_side.mpr
    ⟨squareSyzygy_mem_layer.mpr ⟨a,l,e.symm,n⟩,d⟩))

include r t in
lemma SquareSyzygyTheta.surplus_outer (m : w ∈ (R₀) x z)
    (e : B.Adj w a) : a ∈ (J₀) x z ∪ (R₀) x z := by
  rw [t.outer r,squareSyzygy_mem_core,not_or,not_or,not_or]
  exact ⟨squareSyzygy_surplus_far m e,squareSyzygy_surplus_far
    (by rw [squareSyzygy_surplus_swap]; exact m : w ∈ (R₀) z x) e⟩

end Conway99.Correspondence
