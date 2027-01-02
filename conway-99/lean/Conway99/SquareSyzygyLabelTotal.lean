module

public import Conway99.SquareSyzygyLabelCost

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

local notation "n₀" => Fintype.card W
local notation "Z₀" y => 8 * (18 - (n₀ : ℤ)) +
  2 * (36 - (n₀ : ℤ)) * (Finset.card ((A₀) y) - (4 : ℤ))

include r h p₀ in
theorem SquareSyzygyChart.ends_total :
    ∑ y ∈ (Y₀), ((E₀) y).card = n₀ * 3 := by
  calc
    _ = ∑ y ∈ (Y₀), ∑ i : W, if y ∈ ((N₀) i).image (f i) then 1 else 0 := by
      simp only [sum_boole,Nat.cast_id,squareSyzygyChartEnds]
    _ = ∑ _i : W, 3 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have t : ((N₀) i).image (f i) ⊆ (Y₀) := by
        intro y m
        obtain ⟨j,u,rfl⟩ := mem_image.mp m
        exact squareSyzygy_mem_chart_labels.mpr
          ⟨i,j,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u,rfl⟩
      rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr t,Nat.cast_id,
        card_image_of_injOn (r.label_injective h p₀ i),r.degree]
    _ = _ := by simp

include r h p₀ n₁ in
theorem SquareSyzygyChart.label_total (x : W) :
    ∑ y ∈ (Y₀), (Z₀ y) ≤ 3 * (n₀ : ℤ)^2 := by
  obtain ⟨a,e,_,_⟩ := r.third x x x
  have v : (Y₀).Nonempty :=
    ⟨f x a,squareSyzygy_mem_chart_labels.mpr ⟨x,a,e,rfl⟩⟩
  have d := squareSyzygy_set_fringe h (r.external h p₀ n₁) v
  have u := sum_le_sum (s:=(C₀)) fun _ m => r.node_hits m
  rw [sum_const,nsmul_eq_mul,mul_comm] at u
  have p := mul_nonneg (show (0:ℤ) ≤ 27 + ((Y₀).card : ℤ) by positivity) (sub_nonneg.mpr u)
  rw [card_image_of_injective _ (r.injective h p₀ n₁),card_univ] at d p
  have w : (∑ i ∈ (Y₀), hit G (C₀) i) = ∑ i ∈ (Y₀), (((A₀) i).card : ℤ) :=
    sum_congr rfl fun i _ => r.around_hits h p₀ n₁ i
  rw [w] at d
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [d,p]

include r h p₀ in
theorem SquareSyzygyChart.sixteen_nodes (x : W) : 16 ≤ n₀ := by
  by_contra! p
  have n : Fintype.card W < 18 := by omega
  have f := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at f
  have a := sum_le_sum (s:=(Y₀)) fun _ m => r.label_cost h p₀ n m (by omega)
  rw [← mul_sum,← Nat.cast_sum,r.ends_total h p₀,Nat.cast_mul] at a
  have l := r.label_total h p₀ n x
  have v := r.twelve h p₀ x
  norm_num at a
  have j : (12:ℤ) ≤ n₀ := by exact_mod_cast v
  linarith only [a,l,j]

end Conway99.Correspondence
