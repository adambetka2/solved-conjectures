module

public import Conway99.SquareSyzygyCubicNeighborhood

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

include r h p₀ n₁ in
lemma SquareSyzygyChart.neighbor_bound (e : x ∈ S)
    (w : S.card ≤ (d₀) S x + 3) : (I₀) S S + (d₀) S x + 3 ≤ 3 * S.card := by
  let A := S ∩ (N₀) x
  let T := S \ insert x A
  have v : insert x A ⊆ S := insert_subset e inter_subset_left
  have g : (insert x A).card = (d₀) S x + 1 := card_insert_of_notMem (by simp [A])
  have y : T.card + ((d₀) S x + 1) = S.card := by
    rw [← g]
    exact card_sdiff_add_card_eq_card v
  have k := r.neighbor_internal (show A ⊆ (N₀) x from inter_subset_right)
  have f : (I₀) T (insert x A) ≤ T.card := by
    have q := sum_le_sum (s:=T) fun i m => r.neighbor_external h p₀ n₁ (x:=x) S i m
    simpa [T,A,squareSyzygyIncidence] using q
  have l := squareSyzygy_two_inside (B:=B) (show T.card ≤ 2 by omega)
  have t := squareSyzygy_incidence_split (B:=B)
    (show Disjoint (insert x A) T from disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m)
  have a : insert x A ∪ T = S := union_sdiff_of_subset v
  rw [a] at t
  change _ ≤ 2 * (d₀) S x at k
  omega

lemma squareSyzygy_inside_bound (k : ℕ) (e : ∀ i ∈ S, (d₀) S i ≤ k) :
    (I₀) S S ≤ S.card * k := by
  simpa [squareSyzygyIncidence,smul_eq_mul] using sum_le_sum (s:=S) e

include r h p₀ n₁ in
theorem SquareSyzygyChart.small_boundary (v : S.card ≤ 6) :
    (I₀) S S ≤ 2 * S.card ∧
    (0 < S.card → S.card ≤ 4 → (I₀) S S < 2 * S.card) := by
  constructor
  · by_cases d : ∀ i ∈ S, (d₀) S i ≤ 2
    · simpa [mul_comm] using squareSyzygy_inside_bound 2 d
    push Not at d
    obtain ⟨i,m,e⟩ := d
    have u := r.neighbor_bound h p₀ n₁ m (by omega)
    omega
  intro p l
  by_cases d : ∀ i ∈ S, (d₀) S i ≤ 1
  · have u := squareSyzygy_inside_bound 1 d
    omega
  push Not at d
  obtain ⟨i,m,e⟩ := d
  have u := r.neighbor_bound h p₀ n₁ m (by omega)
  omega

end Conway99.Correspondence
