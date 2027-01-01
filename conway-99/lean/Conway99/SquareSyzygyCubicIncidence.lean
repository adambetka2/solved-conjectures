module

public import Conway99.SquareSyzygySeparateLabels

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

def squareSyzygyIncidence (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (S T : Finset W) := ∑ x ∈ S, squareSyzygyCountAt B T x

local notation "I₀" => squareSyzygyIncidence B

lemma squareSyzygy_incidence_expand (S T : Finset W) :
    (I₀) S T = ∑ x ∈ S, ∑ y ∈ T, if B.Adj x y then 1 else 0 := by
  apply sum_congr rfl
  intro i _
  rw [squareSyzygyCountAt,sum_boole,Nat.cast_id]
  congr 1
  ext
  simp

lemma squareSyzygy_incidence_comm (S T : Finset W) : (I₀) S T = (I₀) T S := by
  rw [squareSyzygy_incidence_expand,squareSyzygy_incidence_expand,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases t : B.Adj i j
  · rw [ite_eq_left t,ite_eq_left t.symm]
  rw [ite_eq_right t,ite_eq_right (mt _root_.SimpleGraph.Adj.symm t)]

lemma squareSyzygy_incidence_union {U : Finset W} (d : Disjoint S T) :
    (I₀) (S ∪ T) U = (I₀) S U + (I₀) T U := sum_union d

lemma squareSyzygy_incidence_split (d : Disjoint S T) :
    (I₀) (S ∪ T) (S ∪ T) = (I₀) S S + 2 * (I₀) T S + (I₀) T T := by
  rw [squareSyzygy_incidence_union d,squareSyzygy_incidence_comm S,
    squareSyzygy_incidence_comm T,squareSyzygy_incidence_union d,squareSyzygy_incidence_union d,
    squareSyzygy_incidence_comm S T]
  omega

lemma squareSyzygy_at_le (S : Finset W) (x : W) : (d₀) S x ≤ S.card :=
  card_le_card inter_subset_left

lemma squareSyzygy_at_lt (m : x ∈ S) : (d₀) S x < S.card := by
  have v : S ∩ (N₀) x ⊂ S := by
    refine (ssubset_iff_of_subset inter_subset_left).mpr ⟨x,m,?_⟩
    simp
  exact card_lt_card v

include r in
lemma SquareSyzygyChart.incidence_all (S : Finset W) : (I₀) S univ = S.card * 3 := by
  rw [squareSyzygy_incidence_comm]
  exact squareSyzygy_cubic_sum r.degree S

include r in
lemma SquareSyzygyChart.at_max (S : Finset W) (x : W) : (d₀) S x ≤ 3 := by
  rw [← r.degree x]
  exact card_le_card inter_subset_right

end Conway99.Correspondence
