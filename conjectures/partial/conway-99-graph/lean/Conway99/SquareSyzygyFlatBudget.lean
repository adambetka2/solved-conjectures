module

public import Conway99.SquareSyzygyLevelCharge
public import Conway99.PeriodReach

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
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)
local notation "δ₀" => squareSyzygyExtend G

variable {S : Finset V}

variable {h : G.IsSRGWith 99 14 1 2}
local notation "b₀" => squareSyzygyFreeSize h g t
local notation "q₀" => squareSyzygyGridSize G g t

noncomputable def squareSyzygyExcess (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) : ℤ :=
  ∑ t ∈ squareSyzygyValues h g, (squareSyzygyDebit h g t - squareSyzygyCredit h g t)

theorem squareSyzygy_values_bound (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) :
    540 * ((squareSyzygyValues h g).card : ℤ) ≤
      2103948 + 432 * ((Diagonal.grids G).card : ℤ) + squareSyzygyExcess h g := by
  have a := sum_le_sum (s:=squareSyzygyValues h g) fun t _ => squareSyzygy_level_charge h g t
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,squareSyzygy_free_size_sum h g,
    squareSyzygy_ordered_total h g,squareSyzygy_grid_size_sum h g] at a
  rw [squareSyzygyExcess,sum_sub_distrib]
  omega

theorem squareSyzygy_flat_budget (h : G.IsSRGWith 99 14 1 2) :
    ∃ g ∈ LinearMap.ker (G₀),
      540 * (squareSyzygyFreeFlat h : ℤ) ≤
        2103948 + 432 * ((Diagonal.grids G).card : ℤ) + squareSyzygyExcess h g := by
  obtain ⟨g,p,e⟩ := squareSyzygy_flat_values h
  have a := squareSyzygy_values_bound h g
  exact ⟨g,p,by omega⟩

theorem squareSyzygy_flat_upper (h : G.IsSRGWith 99 14 1 2)
    (a : ∀ g ∈ LinearMap.ker (G₀),
      squareSyzygyExcess h g + 432 * ((Diagonal.grids G).card : ℤ) +
      540 * (squareSyzygyCurvatureRank h univ : ℤ) ≤
      58211 + 540 * (squareSyzygyBlockLoss h univ : ℤ)) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  obtain ⟨g,p,e⟩ := squareSyzygy_flat_budget h
  have u := a g p
  apply squareSyzygy_exchange_upper h
  omega

theorem squareSyzygy_flat_limit (h : G.IsSRGWith 99 14 1 2)
    (a : ∀ g ∈ LinearMap.ker (G₀),
      squareSyzygyExcess h g + 540 * (squareSyzygyCurvatureRank h univ : ℤ) ≤
      3779 + 540 * (squareSyzygyBlockLoss h univ : ℤ)) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  apply squareSyzygy_flat_upper h
  intro g p
  have b := grid_limit h
  have u := a g p
  omega

end Conway99.Correspondence
