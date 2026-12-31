module

public import Conway99.SquareSyzygyMinimalIncidence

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

open TriangleForest
local notation "π₀" => projF G
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "W₀" => squareSyzygyOuterNodes G g t
variable {S T : Finset V}
open scoped Classical
local notation "M₀" => squareSyzygyMates G g t
local notation "B₁" => squareSyzygyMateMap G g t
local notation "A" => G.adjMatrix ℚ
local notation "J₁" => squareSyzygyMinimalTest G g t
local notation "N₁" => LinearMap.ker (J₁)
local notation "D₁" => squareSyzygyOutsideMap G
local notation "B₀" => squareSyzygyOuterGraph G g t
local notation "E₁" => squareSyzygyInducedSpace G (P₀) 3
local notation "C₁" => ((B₁) - (3:ℚ) • LinearMap.id)
lemma squareSyzygy_minimal_symmetric (x y : V → ℚ) :
    (B₁) x ⬝ᵥ y = x ⬝ᵥ (B₁) y := by
  change (∑ i, (∑ j ∈ (M₀) i, x j) * y i) = ∑ i, x i * ∑ j ∈ (M₀) i, y j
  have b (i : V) (f : V → ℚ) : ∑ j ∈ (M₀) i, f j =
      ∑ j, if j ∈ (M₀) i then f j else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [b,sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    exact if_congr squareSyzygy_mates_symm rfl rfl

theorem squareSyzygy_minimal_form (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i, i ∉ (P₀) → w i = 0) :
    w ⬝ᵥ ((B₁) w + (2:ℚ) • w) = ∑ S ∈ (W₀), (∑ i ∈ S, w i)^2 := by
  calc
    _ = ∑ i, ∑ S ∈ (W₀), if i ∈ S then w i * ∑ j ∈ S, w j else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,← mul_sum,squareSyzygy_minimal_incidence h p q e a]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,sq]

theorem squareSyzygy_minimal_strict (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i, i ∉ (P₀) → w i = 0)
    (b : (B₁) w + (2:ℚ) • w ≠ 0) : 0 < w ⬝ᵥ ((B₁) w + (2:ℚ) • w) := by
  rw [squareSyzygy_minimal_form h p q e a]
  by_contra! r
  have z := le_antisymm r (sum_nonneg fun _ _ => sq_nonneg _)
  have s := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z
  apply b
  funext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← squareSyzygy_minimal_incidence h p q e a]
  exact sum_eq_zero fun T m => sq_eq_zero_iff.mp (s T (mem_filter.mp m).1)

end Conway99.Correspondence
