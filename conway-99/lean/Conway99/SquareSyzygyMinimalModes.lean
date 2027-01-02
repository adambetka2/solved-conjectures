module

public import Conway99.SquareSyzygyMinimalKernel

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
lemma squareSyzygy_mates_center (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i, i ∉ (P₀) → w i = 0) :
    ∑ i, (B₁) w i = 4 * ∑ i, w i := by
  calc
    _ = ∑ i, ∑ j, if i ∈ (M₀) j then w j else 0 := by
      refine sum_congr rfl fun i _ => ?_
      change (∑ j ∈ (M₀) i, w j) = _
      simp_rw [squareSyzygy_mates_symm (j:=i),← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      by_cases m : j ∈ (P₀)
      · rw [squareSyzygy_mates_size h p q e m]; norm_num
      rw [a j m,mul_zero,mul_zero]

lemma squareSyzygy_minimal_center (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (r : w ∈ (N₁)) : ∑ i, w i = 0 := by
  have b := squareSyzygy_mates_center h p q e (w:=w) (fun _ m => squareSyzygy_minimal_support r m)
  simp only [squareSyzygy_minimal_kernel h p q e r,Pi.smul_apply,smul_eq_mul,← mul_sum] at b
  linarith

lemma squareSyzygy_mates_collapse (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i, i ∉ (P₀) → w i = 0) (m : i ∈ (P₀)) :
    ((A) *ᵥ w) i = (B₁) ((B₁) w) i - (B₁) w i - 4 * w i := by
  have b : ∑ j ∈ G.neighborFinset i ∩ (P₀), w j = ∑ j ∈ G.neighborFinset i, w j :=
    sum_subset inter_subset_left fun j b c => a j fun v => c (mem_inter.mpr ⟨b,v⟩)
  rw [squareSyzygy_mates_identity h p q e m,b,_root_.SimpleGraph.adjMatrix_mulVec_apply]
  ring

theorem squareSyzygy_minimal_induced (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (r : w ∈ (N₁)) (m : i ∈ (P₀)) : ((A) *ᵥ w) i = 2 * w i := by
  rw [squareSyzygy_mates_collapse h p q e (fun _ u => squareSyzygy_minimal_support r u) m,
    squareSyzygy_minimal_kernel h p q e r,map_smul,squareSyzygy_minimal_kernel h p q e r]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end Conway99.Correspondence
