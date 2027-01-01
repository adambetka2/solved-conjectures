module

public import Conway99.SquareSyzygySavingProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

local notation "m₀" => squareSyzygyTurnCost G g t
local notation "d₀" => Diagonal.double

local notation "σ₀" => squareSyzygyTurnSaving G
local notation "s₀" => squareSyzygyRowSaving G g t
local notation "w₀" => squareSyzygyLevelWeight G g t (squareSyzygyTurnSaving G)
local notation "q₀" => squareSyzygyGridSize G g t

lemma squareSyzygy_saving_rows (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    squareSyzygyLevelWeight G g t (squareSyzygyTurnSaving G) =
      ∑ i, squareSyzygyRowSaving G g t i := by
  classical
  unfold squareSyzygyLevelWeight
  apply sum_congr rfl
  intro i _
  symm
  simp only [squareSyzygyRowSaving,squareSyzygyRootPairs,sum_filter,Fintype.sum_prod_type]
  rw [← sum_subset (subset_univ (across G i)) (f:=fun j => ∑ k,
    if SquareSyzygyLevel G g t i j k then (σ₀) i j k else 0) (by
      intro j _ m
      exact sum_eq_zero fun _ _ => ite_eq_right fun l => m l.1)]
  refine sum_congr rfl fun j m => ?_
  rw [← sum_subset (subset_univ (far G i j)) (f:=fun k =>
    if SquareSyzygyLevel G g t i j k then (σ₀) i j k else 0) (by
      intro k _ n
      exact ite_eq_right fun l => n l.2.1)]
  exact sum_congr rfl fun k n => by simp only [SquareSyzygyLevel,m,n,true_and]

lemma squareSyzygy_saving_order (h : G.IsSRGWith 99 14 1 2) :
    (w₀) + 5 * (q₀) ≤ 2 * (o₀) := by
  rw [squareSyzygy_saving_rows,squareSyzygy_grid_rows,squareSyzygyOrderedSize,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  rw [squareSyzygyRowSaving,squareSyzygyGridRow,mul_sum,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ (R₀) i, (2:ℤ) := by
      refine sum_le_sum ?_
      rintro ⟨j,k⟩ a
      exact (squareSyzygy_root_pair.mp a).saving_upper h
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem squareSyzygy_saving_outer (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : (P₀).Nonempty) :
    (w₀) ≤ 12 * ((o₀) - 180) := by
  by_cases b : (o₀) ≤ 216
  · have l := squareSyzygy_saving_projection h p q
    have d := squareSyzygy_outer_minimum h p q a
    have e := mul_le_mul_of_nonneg_right b (show 0 ≤ (o₀) - 180 by omega)
    rw [squareSyzygy_saving_rows]
    omega
  have v := squareSyzygy_saving_order (g:=g) (t:=t) h
  have d := squareSyzygy_grid_size_nonneg g t
  omega

theorem squareSyzygy_saving_level (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (a : t ∈ squareSyzygyValues h g) :
    2160 + (w₀) ≤ 48 * squareSyzygyFreeSize h g t + 4 * (o₀) + 45 * (q₀) := by
  have v := squareSyzygy_saving_order (g:=g) (t:=t) h
  have d := squareSyzygy_grid_size_nonneg g t
  have e := squareSyzygy_grid_le_order g t
  have b := squareSyzygy_ordered_free h g t
  by_cases q : (F₀)
  · by_cases s : (P₀).Nonempty
    · have l := squareSyzygy_saving_outer h p q s
      omega
    have u := (squareSyzygy_label_nonempty (t:=t) h p).not.mp s
    have c := squareSyzygy_centered_minimum p a (by omega)
    omega
  have c := squareSyzygy_grid_level h p q
  omega

end Conway99.Correspondence
