module

public import Conway99.SquareSyzygyExteriorWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
open scoped Classical
local notation "W₀" => squareSyzygyOuterNodes G 0 0
local notation "R₀" => squareSyzygyRootPairs G 0 0
local notation "L₀" => SquareSyzygyLevel G 0 0
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)

local notation "Σ₀" => squareSyzygyExteriorSquares G
local notation "Ω" => (↥(W₀) → ℚ)
local notation "𝓜" => squareSpace G

local notation "δ₀" => squareSyzygyExteriorPad G
local notation "P₀" => squareSyzygyExteriorRead G
local notation "T₀" => squareSyzygyExteriorMove G

local notation "m₀" => finrank ℚ (squareSpace G)
local notation "𝓟" => LinearMap.piMap (squareSyzygyExteriorRead G)

variable {S : Finset V}
local notation "G₀" => squareSyzygyGradient G
local notation "F₀" => squareSyzygyExteriorFlat G
local notation "E₀" => squareSyzygyExteriorLocal G
local notation "C₀" => squareSyzygyExteriorChange G
local notation "B₀" => squareSyzygyExteriorLoss G

variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

theorem squareSyzygy_exterior_budget (h : G.IsSRGWith 99 14 1 2)
    {f : Ω} (p : f ∈ LinearMap.ker (T₀)) :
    2160 * ((univ.image f).card : ℤ) ≤ 4814964 + 1620 * ((Diagonal.grids G).card : ℤ) := by
  let d := squareSyzygyExteriorExtend f
  have a := sum_le_sum (s:=univ.image f) fun t m =>
    squareSyzygy_exterior_level_bound h (squareSyzygy_exterior_flat h p)
      (squareSyzygy_exterior_occurs h f m)
  have c : ∑ t ∈ univ.image f, squareSyzygyOrderedSize G d t = 424116 := by
    rw [← squareSyzygy_ordered_total h d]
    simp_rw [squareSyzygy_ordered_sum]
    exact squareSyzygy_exterior_weight h f (fun _ _ _ => 1)
  have b : ∑ t ∈ univ.image f, squareSyzygyGridSize G d t =
      36 * ((Diagonal.grids G).card : ℤ) := by
    rw [← squareSyzygy_grid_size_sum h d]
    exact squareSyzygy_exterior_weight h f (squareSyzygyClosed G)
  have u := squareSyzygy_saving_total h d
  rw [← squareSyzygy_exterior_weight h f (squareSyzygyTurnSaving G)] at u
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at a
  unfold d at c b
  omega

theorem squareSyzygy_exterior_saving (h : G.IsSRGWith 99 14 1 2) :
    20 * (F₀) ≤ 44583 + 15 * (Diagonal.grids G).card := by
  obtain ⟨f,p,e⟩ := squareSyzygy_value_rank (LinearMap.ker (T₀))
  have a := squareSyzygy_exterior_budget h p
  unfold squareSyzygyExteriorFlat
  omega

theorem squareSyzygy_exterior_ceiling (h : G.IsSRGWith 99 14 1 2) :
    (F₀) ≤ 2323 := by
  have a := squareSyzygy_exterior_saving h
  have b := grid_limit h
  omega

end Conway99.Correspondence
