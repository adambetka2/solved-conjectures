module

public import Conway99.SquareSyzygyEndPairs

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
local notation "D₀" => squareSyzygyDistant B

local notation "I₀" => squareSyzygyIncidence B

local notation "E₀" => squareSyzygyChartEnds B f
local notation "A₀" => squareSyzygyChartAround G c
local notation "U₀" => squareSyzygyChartUnused B G c f

include r h p₀ in
lemma SquareSyzygyChart.end_partition (y : V) (T : Finset W) :
    (I₀) ((E₀) y) T + (I₀) ((A₀) y) T + (I₀) ((U₀) y) T = T.card * 3 := by
  let Q := (E₀) y ∪ (A₀) y
  have v : Disjoint Q ((U₀) y) := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
  have u : Q ∪ (U₀) y = univ := union_sdiff_of_subset (subset_univ Q)
  rw [← squareSyzygy_incidence_union (r.ends_disjoint h p₀ y),
    ← squareSyzygy_incidence_union v,u]
  exact squareSyzygy_cubic_sum r.degree T

include r in
lemma SquareSyzygyChart.end_unused (y : V) :
    (I₀) ((E₀) y) ((U₀) y) = 0 := by
  apply sum_eq_zero
  intro i e
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j u
  obtain ⟨p,q⟩ := mem_inter.mp u
  exact (mem_sdiff.mp p).2 (r.end_closed e ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp q))

include r h p₀ in
theorem SquareSyzygyChart.end_boundary (y : V) :
    2 * ((E₀) y).card + 3 * ((U₀) y).card ≤
    3 * ((A₀) y).card + (I₀) ((U₀) y) ((U₀) y) := by
  have u := sum_le_sum (s:=(E₀) y) fun _ p => r.end_lower p
  rw [sum_const,smul_eq_mul] at u
  change _ ≤ (I₀) ((E₀) y) ((A₀) y) at u
  have a := r.end_partition h p₀ y ((A₀) y)
  have b := r.end_partition h p₀ y ((U₀) y)
  rw [r.end_unused y,squareSyzygy_incidence_comm ((A₀) y) ((U₀) y)] at b
  omega

include r h p₀ in
lemma SquareSyzygyChart.end_capacity (y : V) :
    2 * ((E₀) y).card ≤ 3 * ((A₀) y).card := by
  have v := r.end_boundary h p₀ y
  have z := squareSyzygy_inside_bound 3 (S:=(U₀) y)
    (fun i _ => r.at_max ((U₀) y) i)
  omega

include r h p₀ n₁ in
theorem SquareSyzygyChart.end_capacity_small (y : V) (w : ((U₀) y).card ≤ 6) :
    2 * ((E₀) y).card + ((U₀) y).card ≤ 3 * ((A₀) y).card ∧
    (0 < ((U₀) y).card → ((U₀) y).card ≤ 4 →
      2 * ((E₀) y).card + ((U₀) y).card < 3 * ((A₀) y).card) := by
  have v := r.end_boundary h p₀ y
  have z := r.small_boundary h p₀ n₁ w
  omega

end Conway99.Correspondence
