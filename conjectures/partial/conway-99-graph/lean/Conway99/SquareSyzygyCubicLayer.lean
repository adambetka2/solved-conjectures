module

public import Conway99.SquareSyzygyCubicChart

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

def squareSyzygyLayer (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x : W) :=
  (B.neighborFinset x).biUnion fun a => (B.neighborFinset a).erase x

local notation "L₀" => squareSyzygyLayer B

lemma squareSyzygy_mem_layer : b ∈ (L₀) x ↔ ∃ a, B.Adj x a ∧ B.Adj a b ∧ x ≠ b := by
  simp only [squareSyzygyLayer,mem_biUnion,mem_erase,_root_.SimpleGraph.mem_neighborFinset,
    ne_comm (a:=b) (b:=x),and_comm (a:=x ≠ b)]

include r in
lemma SquareSyzygyChart.layer_size (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) : ((L₀) x).card = 6 := by
  have t : (↑((N₀) x) : Set W).PairwiseDisjoint (fun a => ((N₀) a).erase x) := by
    intro a m i n e
    apply disjoint_left.mpr
    intro b l k
    exact e (r.branch h s ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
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

include r in
omit [DecidableEq W] in
lemma SquareSyzygyChart.three
    (m : B.Adj x a) (n : B.Adj a b) (p : x ≠ b) (l : B.Adj b z) (q : a ≠ z) :
    c x ≠ c z ∧ f a b ∈ common G (c x) (c z) := by
  refine ⟨?_,mem_common.mpr ⟨r.linked m n p,?_⟩⟩
  · intro e
    have d := r.side l
    rw [← e] at d
    exact (mem_across.mp (r.corner m n p)).2 d.symm
  rw [r.reflected n]
  exact r.linked l.symm n.symm q.symm

include r in
theorem SquareSyzygyChart.beyond (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) (m : B.Adj x a) (n : B.Adj a b)
    (p : x ≠ b) (l : B.Adj b z) (q : a ≠ z) : z ∉ (L₀) x := by
  intro t
  obtain ⟨i,u,v,w⟩ := squareSyzygy_mem_layer.mp t
  obtain ⟨j,o,k,_,e⟩ := r.angle h s u v w
  have d := (r.three m n p l q).2
  rw [e,mem_insert,mem_singleton] at d
  obtain ⟨rfl,rfl⟩ := s.separate m n p u o k (d.resolve_left (s.outside m n p u))
  exact r.no_triangle n l v

include r in
lemma SquareSyzygyChart.layer_clear (l : b ∈ (L₀) x) : x ≠ b ∧ ¬ B.Adj x b := by
  obtain ⟨a,m,n,q⟩ := squareSyzygy_mem_layer.mp l
  exact ⟨q,r.no_triangle m n⟩

include r in
theorem SquareSyzygyChart.layer_independent (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) (l : b ∈ (L₀) x) (q : z ∈ (L₀) x) :
    ¬ B.Adj b z := by
  obtain ⟨a,m,n,k⟩ := squareSyzygy_mem_layer.mp l
  exact fun v => r.beyond h s m n k v (fun e => (r.layer_clear q).2 (e ▸ m)) q

include r in
theorem SquareSyzygyChart.layers_disjoint (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) (d : B.Adj x y) :
    Disjoint ((L₀) x) ((L₀) y) := by
  apply disjoint_left.mpr
  intro b m n
  obtain ⟨a,p,q,l⟩ := squareSyzygy_mem_layer.mp n
  exact r.beyond h s d p (fun e => (r.layer_clear m).2 (e.symm ▸ q)) q l m

end Conway99.Correspondence
