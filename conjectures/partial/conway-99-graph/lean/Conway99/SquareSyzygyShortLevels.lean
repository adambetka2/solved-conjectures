module

public import Conway99.SquareSyzygyFlatBudget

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

def SquareSyzygyShortLevel (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  squareSyzygyFreeSize h g t < 45 ∧ squareSyzygyOrderedSize G g t < 180 ∧
  SquareSyzygyOffGrids G g t ∧
  (squareSyzygyOrderedSize G g t = 0 ∨
    (squareSyzygyLabels G g t).card < 45 ∧
    ∃ i j k, SquareSyzygyLevel G g t i j k ∧ SquareSyzygyMatched G i j k ∧
      8 ≤ (squareSyzygyRootPairs G g t i).card)

noncomputable def squareSyzygyShortLevels (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) : Finset ℚ := by
  classical
  exact (squareSyzygyValues h g).filter (SquareSyzygyShortLevel h g)

lemma squareSyzygy_short_level (p : g ∈ LinearMap.ker (G₀)) (d : 0 < squareSyzygyDebit h g t) :
    SquareSyzygyShortLevel h g t := by
  obtain ⟨a,b,c,_⟩ := squareSyzygy_debit_small p d
  refine ⟨a,b,squareSyzygy_debit_off_grid p d,?_⟩
  have n := squareSyzygy_support_order h p t
  by_cases q : o₀ = 0
  · exact Or.inl q
  exact Or.inr ⟨by omega,squareSyzygy_debit_repeat p d (by omega)⟩

theorem squareSyzygy_excess_short (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) :
    squareSyzygyExcess h g ≤ 540 * ((squareSyzygyShortLevels h g).card : ℤ) := by
  classical
  have a : ∑ t ∈ squareSyzygyValues h g,
      (if SquareSyzygyShortLevel h g t then (540:ℤ) else 0) =
      540 * ((squareSyzygyShortLevels h g).card : ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [← a]
  apply sum_le_sum
  intro t _
  have n := squareSyzygy_support_order h p t
  have u := squareSyzygy_ordered_free h g t
  have v := squareSyzygy_grid_size_nonneg g t
  split
  · unfold squareSyzygyDebit squareSyzygyCredit
    omega
  rename_i l
  have b : ¬ 0 < squareSyzygyDebit h g t := fun z => l (squareSyzygy_short_level p z)
  unfold squareSyzygyCredit
  omega

theorem squareSyzygy_short_upper (h : G.IsSRGWith 99 14 1 2)
    (a : ∀ g ∈ LinearMap.ker (G₀),
      (squareSyzygyShortLevels h g).card + squareSyzygyCurvatureRank h univ ≤
        6 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  apply squareSyzygy_flat_limit h
  intro g p
  have e := squareSyzygy_excess_short h p
  have r := a g p
  omega

theorem squareSyzygy_short_obstruction (h : G.IsSRGWith 99 14 1 2)
    (b : 551 ≤ finrank ℚ (squareSpace G)) :
    ∃ g ∈ LinearMap.ker (G₀),
      7 + squareSyzygyBlockLoss h univ ≤ (squareSyzygyShortLevels h g).card +
        squareSyzygyCurvatureRank h univ := by
  by_contra! e
  have a := squareSyzygy_short_upper h (fun g p => by have := e g p; omega)
  omega

end Conway99.Correspondence
