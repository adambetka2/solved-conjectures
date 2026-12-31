module

public import Conway99.SquareSyzygyTheta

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

def squareSyzygyThetaSide (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :=
  squareSyzygyLayer B x \ B.neighborFinset z

def squareSyzygyCore (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :=
  insert x (B.neighborFinset x) ∪ insert z (B.neighborFinset z)

local notation "U₀" => squareSyzygyThetaSide B
local notation "H₀" => squareSyzygyCore B

lemma squareSyzygy_mem_side : u ∈ (U₀) x z ↔ u ∈ (L₀) x ∧ ¬ B.Adj z u := by
  simp [squareSyzygyThetaSide]

lemma squareSyzygy_mem_core : a ∈ (H₀) x z ↔ (a = x ∨ B.Adj x a) ∨ (a = z ∨ B.Adj z a) := by
  simp only [squareSyzygyCore,mem_union,mem_insert,_root_.SimpleGraph.mem_neighborFinset]

lemma squareSyzygy_core_swap (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) :
    squareSyzygyCore B x z = squareSyzygyCore B z x := union_comm _ _

include r t in
lemma SquareSyzygyTheta.side_card : ((U₀) x z).card = 3 := by
  rw [squareSyzygyThetaSide,card_sdiff_of_subset t.left,t.long.size r,r.degree]

include r t in
lemma SquareSyzygyTheta.core_card : ((H₀) x z).card = 8 := by
  have d : Disjoint (insert x ((N₀) x)) (insert z ((N₀) z)) := by
    apply disjoint_left.mpr
    intro a m n
    simp only [mem_insert,_root_.SimpleGraph.mem_neighborFinset] at m n
    rcases m with e|e
    · subst a
      exact n.elim t.ne (fun l => t.non l.symm)
    exact n.elim (fun l => t.non (l ▸ e)) (t.separate r e)
  rw [squareSyzygyCore,card_union_of_disjoint d,card_insert_of_notMem (by simp),
    card_insert_of_notMem (by simp),r.degree,r.degree]

include r t in
lemma SquareSyzygyTheta.off_core (m : u ∈ (U₀) x z) : u ∉ (H₀) x z := by
  obtain ⟨a,b⟩ := squareSyzygy_mem_side.mp m
  have d := r.layer_clear a
  intro l
  rcases squareSyzygy_mem_core.mp l with (q|q)|(q|q)
  · exact d.1 q.symm
  · exact d.2 q
  · exact t.miss r (q ▸ a)
  exact b q

include t in
lemma SquareSyzygyTheta.sides_disjoint : Disjoint ((U₀) x z) ((U₀) z x) := by
  apply disjoint_left.mpr
  intro a m n
  obtain ⟨b,p,q,_⟩ := squareSyzygy_mem_layer.mp (squareSyzygy_mem_side.mp n).1
  exact t.long.layer (t.left ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p))
    (squareSyzygy_mem_side.mp m).1 q

include r t in
theorem SquareSyzygyTheta.stem (m : u ∈ (U₀) x z) (n : B.Adj a u) (l : a ∈ (H₀) x z) :
    B.Adj x a := by
  have d := squareSyzygy_mem_side.mp m
  rcases squareSyzygy_mem_core.mp l with (q|q)|(q|q)
  · exact ((r.layer_clear d.1).2 (q ▸ n)).elim
  · exact q
  · exact (d.2 (q ▸ n)).elim
  exact (t.long.layer (t.left ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr q)) d.1 n).elim

include t in
theorem SquareSyzygyTheta.side_extra (m : B.Adj x a) (n : B.Adj z b)
    (l : B.Adj a b) (p : B.Adj a u) (d : x ≠ u) (v : b ≠ u) :
    u ∈ (U₀) x z :=
  squareSyzygy_mem_side.mpr ⟨squareSyzygy_mem_layer.mpr ⟨a,m,p,d⟩,
    fun k => v (t.partner m n l k p)⟩

end Conway99.Correspondence
