module

public import Conway99.SquareSyzygyEndParity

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

variable (n₂ : Fintype.card W = 16)

include r h p₀ n₁ in
theorem SquareSyzygyChart.unused_neighbors (m : y₀ ∈ (Y₀)) :
    2 * ((U₀) y₀).card ≤ (I₀) ((U₀) y₀) ((U₀) y₀) := by
  have v := r.end_partition h p₀ y₀ ((U₀) y₀)
  rw [r.end_unused y₀,squareSyzygy_incidence_comm ((A₀) y₀) ((U₀) y₀)] at v
  have u := sum_le_sum (s:=(U₀) y₀) fun i p => r.outside_ends h p₀ n₁ m
    (show i ∉ (E₀) y₀ from fun k => (mem_sdiff.mp p).2 (mem_union_left _ k))
  rw [sum_const,smul_eq_mul] at u
  change (I₀) ((U₀) y₀) ((A₀) y₀) ≤ _ at u
  omega

include r h p₀ n₁ in
theorem SquareSyzygyChart.unused_gap (m : y₀ ∈ (Y₀)) :
    ((U₀) y₀).card = 0 ∨ 5 ≤ ((U₀) y₀).card := by
  have t := r.unused_neighbors h p₀ n₁ m
  have l := r.small_boundary h p₀ n₁ (S:=(U₀) y₀)
  omega

include r h p₀ n₂ in
theorem SquareSyzygyChart.heavy_label (m : y₀ ∈ (Y₀)) (q : 4 < ((E₀) y₀).card) :
    8 ≤ ((A₀) y₀).card := by
  have p : Fintype.card W < 18 := by omega
  have t := r.unused_gap h p₀ p m
  have v := r.ends_card h p₀ y₀
  have w := r.around_lower h p₀ p m
  have u := r.end_capacity_small h p₀ p y₀
  obtain ⟨k,d⟩ := r.ends_even h p₀ y₀
  omega

end Conway99.Correspondence
