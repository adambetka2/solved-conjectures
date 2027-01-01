module

public import Conway99.SquareSyzygyClawCover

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

include r in
theorem SquareSyzygyChart.six (x : W) : 6 ≤ Fintype.card W := by
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < ((N₀) x).card by rw [r.degree]; decide)
  have e := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  have t : Disjoint ((N₀) x) ((N₀) y) := by
    apply disjoint_left.mpr
    intro z l k
    exact r.no_triangle e ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp l)
  have l := card_le_univ ((N₀) x ∪ (N₀) y)
  rw [card_union_of_disjoint t,r.degree,r.degree] at l
  exact l

include r in
theorem SquareSyzygyChart.sixteen (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) : 16 ≤ Fintype.card W := by
  let L := (L₀) x
  have w : SquareSyzygySix B L :=
    ⟨r.layer_size h s,fun _ m _ n => r.layer_independent h s m n,r.layer_cap h s⟩
  have v : (insert x L).card = 7 := by
    rw [card_insert_of_notMem (fun m => (r.layer_clear m).1 rfl),w.1]
  have z (y : W) : (d₀) L y + (if y ∈ insert x L then 2 else 0) ≤ 2 := by
    split
    next m =>
      rcases mem_insert.mp m with rfl|u
      · rw [show (d₀) L _ = 0 from r.layer_zero _]
      rw [w.zero u]
    next => simpa using w.2.2 y
  have t := sum_le_sum (s:=univ) fun y _ => z y
  have u : univ.filter (fun y => y ∈ insert x L) = insert x L := by ext; simp
  rw [sum_add_distrib,squareSyzygy_cubic_sum r.degree,← sum_filter,u,sum_const,sum_const,
    card_univ,smul_eq_mul,smul_eq_mul,w.1,v] at t
  omega

end Conway99.Correspondence
