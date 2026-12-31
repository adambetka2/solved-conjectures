module

public import Conway99.SquareSyzygyClawBudget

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

structure SquareSyzygyLong (B : _root_.SimpleGraph W) [DecidableRel B.Adj] : Prop where
  branch {x a b i : W} : B.Adj x a → B.Adj a b → x ≠ b → B.Adj x i → B.Adj i b → a = i
  layer {x a b : W} : a ∈ squareSyzygyLayer B x → b ∈ squareSyzygyLayer B x → ¬ B.Adj a b

variable (s : SquareSyzygyLong B)

include r s in
lemma SquareSyzygyLong.size (x : W) : ((L₀) x).card = 6 := by
  have t : (↑((N₀) x) : Set W).PairwiseDisjoint (fun a => ((N₀) a).erase x) := by
    intro a m i n e
    apply disjoint_left.mpr
    intro b l k
    exact e (s.branch ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp l).2)
      (mem_erase.mp l).1.symm ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp k).2))
  rw [squareSyzygyLayer,card_biUnion t]
  have z : (∑ a ∈ (N₀) x, (((N₀) a).erase x).card) = ∑ _a ∈ (N₀) x, 2 := by
    apply sum_congr rfl
    intro a m
    rw [card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m).symm),r.degree]
  rw [z,sum_const,r.degree,smul_eq_mul]

include r s in
lemma SquareSyzygyLong.disjoint (d : B.Adj x y) :
    Disjoint ((L₀) x) ((L₀) y) := by
  apply disjoint_left.mpr
  intro b m n
  obtain ⟨a,p,q,_⟩ := squareSyzygy_mem_layer.mp n
  have k : x ≠ a := fun e => (r.layer_clear m).2 (e.symm ▸ q)
  exact s.layer (squareSyzygy_mem_layer.mpr ⟨y,d,p,k⟩) m q

include r in
lemma SquareSyzygyChart.neighbors (m : B.Adj x a) (n : B.Adj x b) (p : B.Adj x d)
    (u : a ≠ b) (v : a ≠ d) (w : b ≠ d) : (N₀) x = {a,b,d} := by
  symm
  apply eq_of_subset_of_card_le
  · intro j l
    simp only [mem_insert,mem_singleton] at l
    rw [_root_.SimpleGraph.mem_neighborFinset]
    rcases l with rfl|rfl|rfl <;> assumption
  rw [r.degree,card_eq_three.mpr ⟨a,b,d,u,v,w,rfl⟩]

include r s in
theorem SquareSyzygyLong.full (n : Fintype.card W < 18) (x : W) :
    ∃ a z, (a = x ∨ B.Adj x a) ∧ (N₀) z ⊆ (L₀) a := by
  by_contra! p
  have e (a : W) (l : a = x ∨ B.Adj x a) : SquareSyzygySix B ((L₀) a) := by
    refine ⟨s.size r _,fun _ u _ v => s.layer u v,?_⟩
    intro z
    have d := r.degree z
    have u : (L₀) a ∩ (N₀) z ⊂ (N₀) z :=
      ⟨inter_subset_right, fun k => p a z l (Subset.trans k inter_subset_left)⟩
    have t := card_lt_card u
    rw [squareSyzygyCountAt]
    omega
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < ((N₀) x).card by rw [r.degree]; decide)
  have f := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  apply n.not_ge
  refine squareSyzygy_cubic_sets r.degree (e x (.inl rfl)) (e y (.inr f))
    (s.disjoint r f) ?_ ?_ f.ne (r.layer_zero x) (r.layer_zero y)
  · intro l
    exact (mem_union.mp l).elim (fun k => (r.layer_clear k).1 rfl)
      (fun k => (r.layer_clear k).2 f.symm)
  intro l
  exact (mem_union.mp l).elim (fun k => (r.layer_clear k).2 f)
    (fun k => (r.layer_clear k).1 rfl)

end Conway99.Correspondence
