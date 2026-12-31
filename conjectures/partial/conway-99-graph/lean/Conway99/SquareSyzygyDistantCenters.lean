module

public import Conway99.SquareSyzygyChartLabels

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

local notation "C₀" => univ.image c
local notation "Y₀" => squareSyzygyChartLabels B f

variable (n₁ : Fintype.card W < 18)

def squareSyzygyDistant (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x : W) :=
  univ \ (insert x (B.neighborFinset x) ∪ squareSyzygyLayer B x)

local notation "D₀" => squareSyzygyDistant B

lemma squareSyzygy_mem_distant :
    z ∈ (D₀) x ↔ z ≠ x ∧ ¬ B.Adj x z ∧ z ∉ (L₀) x := by
  simp [squareSyzygyDistant,not_or]

include r h p₀ n₁ in
lemma SquareSyzygyChart.six_steps (x : W) : ((L₀) x).card = 6 := by
  have t : (↑((N₀) x) : Set W).PairwiseDisjoint (fun a => ((N₀) a).erase x) := by
    intro a m i n e
    apply disjoint_left.mpr
    intro b l k
    exact e (r.branch_small h p₀ n₁ ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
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

include r h p₀ n₁ in
theorem SquareSyzygyChart.distant_count (x : W) :
    ((D₀) x).card + 10 = Fintype.card W := by
  have d : Disjoint (insert x ((N₀) x)) ((L₀) x) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨m,n⟩ := r.layer_clear b
    rw [mem_insert,_root_.SimpleGraph.mem_neighborFinset] at a
    exact n (a.resolve_left m.symm)
  have z := r.ten h p₀ x
  rw [squareSyzygyDistant,card_sdiff_of_subset (subset_univ _),
    card_union_of_disjoint d,card_insert_of_notMem (by simp),r.degree,card_univ,
    r.six_steps h p₀ n₁ x]
  omega

include r in
lemma SquareSyzygyChart.distant_neighbor (m : G.Adj (c x) (c z)) (l : ¬ B.Adj x z) :
    z ∈ (D₀) x := by
  refine squareSyzygy_mem_distant.mpr ⟨fun p => m.ne (congrArg c p.symm),l,fun k => ?_⟩
  obtain ⟨a,u,v,p⟩ := squareSyzygy_mem_layer.mp k
  exact (mem_across.mp (r.corner u v p)).2 m

include r in
theorem SquareSyzygyChart.distant_label (e : c x ∈ (Y₀)) :
    ∃ z ∈ (D₀) x, G.Adj (c x) (c z) := by
  by_contra! p
  have t : (C₀) ∩ G.neighborFinset (c x) ⊆ ((N₀) x).image c := by
    intro l d
    obtain ⟨u,v⟩ := mem_inter.mp d
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    have m := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v
    refine mem_image_of_mem c ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr ?_)
    by_contra k
    exact p i (r.distant_neighbor m k) m
  have b := (card_le_card t).trans card_image_le
  rw [r.degree] at b
  have v := r.label_hits e
  rw [hit_eq] at v
  omega

end Conway99.Correspondence
