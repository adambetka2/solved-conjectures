module

public import Conway99.SquareSyzygyCycleOrder

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)
  (s : circuit B x a z b)

include r h p₀ in
lemma SquareSyzygyChart.branch_small (n : Fintype.card W < 18)
    (e : B.Adj x a) (l : B.Adj a z) (m : x ≠ z) (u : B.Adj x b) (v : B.Adj b z) : a = b := by
  by_contra q
  exact n.not_ge (r.square_order h p₀ (show circuit B x a z b from ⟨m,q,e,l,v.symm,u.symm⟩))

include r h p₀ in
theorem SquareSyzygyChart.ten (x : W) : 10 ≤ Fintype.card W := by
  by_cases n : 18 ≤ Fintype.card W
  · omega
  have p (z : W) : (d₀) ((N₀) x) z + (if z ∈ (N₀) x then 1 else 0) ≤
      1 + (if z = x then 2 else 0) := by
    unfold squareSyzygyCountAt
    by_cases q : z = x
    · subst z; simp [r.degree]
    rw [ite_eq_right q]
    split
    next v =>
      have d : Disjoint ((N₀) x) ((N₀) z) := by
        apply disjoint_left.mpr
        intro a l k
        exact r.no_triangle ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp l)
          ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k).symm
          ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v)
      simp [disjoint_iff_inter_eq_empty.mp d]
    next =>
      rw [add_zero,add_zero]
      apply card_le_one.mpr
      intro i l j k
      simp only [mem_inter,_root_.SimpleGraph.mem_neighborFinset] at l k
      exact r.branch_small h p₀ (not_le.mp n) l.1 l.2.symm (Ne.symm q) k.1 k.2.symm
  have v := sum_le_sum (s:=univ) fun z _ => p z
  rw [sum_add_distrib,sum_add_distrib,squareSyzygy_cubic_sum r.degree,sum_boole,
    filter_mem_eq_inter,univ_inter,r.degree,sum_const,card_univ,smul_eq_mul] at v
  simp at v
  omega

end Conway99.Correspondence
