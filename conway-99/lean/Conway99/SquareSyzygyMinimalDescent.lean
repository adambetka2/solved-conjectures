module

public import Conway99.SquareSyzygyMinimalMetric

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
local notation "C₁" => ((B₁) - (3:ℚ) • (LinearMap.id : (V → ℚ) →ₗ[ℚ] (V → ℚ)))
lemma squareSyzygy_minimal_shift (w : V → ℚ) :
    (C₁) w = (B₁) w - (3:ℚ) • w := rfl

lemma squareSyzygy_minimal_resolvent (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i, i ∉ (P₀) → w i = 0) :
    w ∈ (E₁) ↔ (B₁) ((C₁) w) + (2:ℚ) • (C₁) w = w := by
  constructor
  · intro l
    funext i
    by_cases m : i ∈ (P₀)
    · have b : ((A) *ᵥ w) i = 3 * w i := l.2 i m
      rw [squareSyzygy_mates_collapse h p q e a m] at b
      simp only [squareSyzygy_minimal_shift,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,
        Pi.smul_apply,smul_eq_mul]
      linarith
    have d (z : V → ℚ) : (B₁) z i = 0 := by
      change ∑ j ∈ (M₀) i, z j = 0
      rw [squareSyzygy_mates_empty m,sum_empty]
    rw [Pi.add_apply,d,Pi.smul_apply,squareSyzygy_minimal_shift,Pi.sub_apply,d,
      Pi.smul_apply,a i m]
    simp
  intro l
  refine ⟨a,fun i m => ?_⟩
  rw [squareSyzygy_mates_collapse h p q e a m]
  have z := congrFun l i
  simp only [squareSyzygy_minimal_shift,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul] at z
  linarith

theorem squareSyzygy_minimal_stable (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (m : w ∈ (E₁)) : (C₁) w ∈ (E₁) := by
  have a : ∀ i, i ∉ (P₀) → (C₁) w i = 0 := by
    intro i l
    rw [squareSyzygy_minimal_shift,Pi.sub_apply,Pi.smul_apply,m.1 i l,smul_zero,sub_zero]
    change ∑ j ∈ (M₀) i, w j = 0
    rw [squareSyzygy_mates_empty l,sum_empty]
  apply (squareSyzygy_minimal_resolvent h p q e a).mpr
  have y := (squareSyzygy_minimal_resolvent h p q e m.1).mp m
  have z := congrArg (C₁) y
  rw [map_add,map_smul] at z
  refine Eq.trans ?_ z
  simp only [squareSyzygy_minimal_shift,map_sub,map_smul]

theorem squareSyzygy_minimal_descent (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (m : w ∈ (E₁)) (n : w ≠ 0) :
    (C₁) w ≠ 0 ∧ (C₁) w ⬝ᵥ (C₁) w < w ⬝ᵥ w := by
  have y := (squareSyzygy_minimal_resolvent h p q e m.1).mp m
  have b := squareSyzygy_minimal_stable h p q e m
  have a := squareSyzygy_minimal_strict h p q e b.1 (y.symm ▸ n)
  rw [y] at a
  refine ⟨fun z => ?_,?_⟩
  · rw [z,zero_dotProduct] at a
    exact (lt_irrefl _ a)
  have f : (C₁) ((C₁) w) = w - (5:ℚ) • (C₁) w := by
    rw [squareSyzygy_minimal_shift ((C₁) w),eq_sub_iff_add_eq.mpr y]
    module
  have v : (C₁) w ⬝ᵥ (C₁) w = (C₁) ((C₁) w) ⬝ᵥ w := by
    conv => lhs; rhs; rw [squareSyzygy_minimal_shift]
    rw [squareSyzygy_minimal_shift ((C₁) w),sub_dotProduct,dotProduct_sub,
      squareSyzygy_minimal_symmetric,smul_dotProduct,dotProduct_smul]
  rw [v,f,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  linarith

end Conway99.Correspondence
