module

public import Conway99.SquareSyzygySavingLevel
public import Conway99.Crossings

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

lemma squareSyzygy_saving_pair (h : G.IsSRGWith 99 14 1 2) (a : j ∈ across G i) :
    33 ≤ ∑ k ∈ far G i j, (σ₀) i j k := by
  have b := Diagonal.sum_double h a
  have c := Diagonal.sum_double h (Diagonal.reverse a)
  rw [Diagonal.far_symm G j] at c
  have d : 0 ≤ Diagonal.directions G i j := Rigidity.mass_nonneg _ _
  simp only [squareSyzygyTurnSaving,sum_sub_distrib,← mul_sum,Diagonal.turn_sum h a]
  omega

theorem squareSyzygy_saving_total (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) :
    274428 ≤ ∑ t ∈ squareSyzygyValues h g,
      squareSyzygyLevelWeight G g t (squareSyzygyTurnSaving G) := by
  rw [squareSyzygy_level_weight_sum]
  calc
    _ = ∑ i, ∑ _ ∈ across G i, (33:ℤ) := by
      simp [count_across h,h.card]
    _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum fun _ m => squareSyzygy_saving_pair h m

theorem squareSyzygy_saving_values (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) :
    2160 * ((squareSyzygyValues h g).card : ℤ) ≤
      8141364 + 1620 * ((Diagonal.grids G).card : ℤ) := by
  have a := sum_le_sum (s:=squareSyzygyValues h g) fun _ m => squareSyzygy_saving_level h p m
  have u := squareSyzygy_saving_total h g
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,squareSyzygy_free_size_sum h g,
    squareSyzygy_ordered_total h g,squareSyzygy_grid_size_sum h g] at a
  omega

theorem squareSyzygy_flat_saving (h : G.IsSRGWith 99 14 1 2) :
    20 * squareSyzygyFreeFlat h ≤ 75383 + 15 * (Diagonal.grids G).card := by
  obtain ⟨g,p,e⟩ := squareSyzygy_flat_values h
  have a := squareSyzygy_saving_values h p
  omega

theorem squareSyzygy_flat_ceiling (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyFreeFlat h ≤ 3863 := by
  have a := squareSyzygy_flat_saving h
  have b := grid_limit h
  omega

end Conway99.Correspondence
