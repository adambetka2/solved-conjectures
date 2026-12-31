module

public import Conway99.SquareSyzygyEndBoundary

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

include r h p₀ n₁ in
theorem SquareSyzygyChart.repeated_cost (m : y₀ ∈ (Y₀))
    (p : 2 < ((E₀) y₀).card) (u : ((A₀) y₀).card = 4) :
    16 ≤ Fintype.card W := by
  obtain ⟨x,_,_,_⟩ := squareSyzygy_mem_chart_labels.mp m
  have v := r.twelve h p₀ x
  have a := r.ends_card h p₀ y₀
  have l := r.pair_repeated h p₀ m p
  have g := r.end_capacity h p₀ y₀
  have f := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at f
  have k := r.end_capacity_small h p₀ n₁ y₀
  omega

include r h p₀ n₁ in
lemma SquareSyzygyChart.five_cost (u : ((A₀) y₀).card = 5)
    (v : 14 ≤ Fintype.card W) : ((E₀) y₀).card ≤ 5 := by
  have a := r.ends_card h p₀ y₀
  have g := r.end_capacity h p₀ y₀
  have k := r.end_capacity_small h p₀ n₁ y₀
  omega

include r h p₀ n₁ in
theorem SquareSyzygyChart.label_cost (m : y₀ ∈ (Y₀)) (v : Fintype.card W ≤ 14) :
    ((Fintype.card W : ℤ) + 1) * ((E₀) y₀).card ≤
      8 * (18 - (Fintype.card W : ℤ)) +
      2 * (36 - (Fintype.card W : ℤ)) * (((A₀) y₀).card - (4 : ℤ)) := by
  obtain ⟨x,_,_,_⟩ := squareSyzygy_mem_chart_labels.mp m
  have g := r.twelve h p₀ x
  have a := r.ends_card h p₀ y₀
  have t := r.end_capacity h p₀ y₀
  have k := r.around_lower h p₀ n₁ m
  have l := r.repeated_cost h p₀ n₁ m
  have b := r.five_cost h p₀ n₁ (y₀:=y₀)
  have f := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at f
  by_cases z : Fintype.card W = 14
  · rw [z]
    omega
  have q : Fintype.card W = 12 := by omega
  rw [q]
  omega

end Conway99.Correspondence
