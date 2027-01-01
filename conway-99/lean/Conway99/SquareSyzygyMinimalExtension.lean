module

public import Conway99.SquareSyzygyMinimalLattice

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
local notation "E" => eigenspaceE G
local notation "F" => eigenspaceF G
local notation "A₁" => pairCutPointEval
theorem squareSyzygy_minimal_positive_zero (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : w ∈ (E)) (b : ∀ i, i ∉ (P₀) → w i = 0) : w = 0 := by
  rw [eigenspaceE,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at a
  have n : w ∈ (E₁) := ⟨b,by
    intro i _
    rw [a,Pi.smul_apply,smul_eq_mul]⟩
  rw [squareSyzygy_minimal_exclusion h p q e] at n
  exact n

theorem squareSyzygy_minimal_onto (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    (E).map ((A₁) (P₀)ᶜ) = ⊤ := by
  have a : (E) ⊓ LinearMap.ker ((A₁) (P₀)ᶜ) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro w m
    exact squareSyzygy_minimal_positive_zero h p q e m.1 fun i l =>
      congrFun (LinearMap.mem_ker.mp m.2) ⟨i,mem_compl.mpr l⟩
  have b := restrict_rank (E) ((A₁) (P₀)ᶜ)
  rw [a,finrank_bot,add_zero,finrank_eigenspaceE h] at b
  apply Submodule.eq_top_of_finrank_eq
  rw [b,Module.finrank_pi,Fintype.card_coe,card_compl,h.1,
    (squareSyzygy_minimal_partition h p q e).1]

theorem squareSyzygy_minimal_extension (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) (v : V → ℚ) :
    ∃! w : V → ℚ, w ∈ (E) ∧ ∀ i, i ∉ (P₀) → w i = v i := by
  have a : (A₁) (P₀)ᶜ v ∈ (E).map ((A₁) (P₀)ᶜ) := by
    rw [squareSyzygy_minimal_onto h p q e]
    exact Submodule.mem_top
  obtain ⟨w,m,b⟩ := a
  have l (i) (u : i ∉ (P₀)) : w i = v i := congrFun b ⟨i,mem_compl.mpr u⟩
  refine ⟨w,⟨m,l⟩,fun x d => sub_eq_zero.mp ?_⟩
  exact squareSyzygy_minimal_positive_zero h p q e ((E).sub_mem d.1 m)
    fun i u => by rw [Pi.sub_apply,d.2 i u,l i u,sub_self]

theorem squareSyzygy_minimal_negative_zero (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {v : V → ℚ} (a : v ∈ (F)) (b : ∀ i ∈ (P₀), v i = 0) : v = 0 := by
  obtain ⟨w,⟨m,l⟩,_⟩ := squareSyzygy_minimal_extension h p q e v
  have y : v ⬝ᵥ ((A) *ᵥ w) = ((A) *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,adjMatrix_transpose]
  rw [eigenspaceE,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at m
  rw [eigenspaceF,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at a
  rw [m,a,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at y
  apply TriangleForest.eq_zero_of_dotProduct_self_eq_zero
  have z : v ⬝ᵥ v = v ⬝ᵥ w := by
    refine sum_congr rfl fun i _ => ?_
    by_cases c : i ∈ (P₀)
    · rw [b i c,zero_mul,zero_mul]
    rw [l i c]
  linarith

end Conway99.Correspondence
