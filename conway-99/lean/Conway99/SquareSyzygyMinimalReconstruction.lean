module

public import Conway99.SquareSyzygyMinimalBasis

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
theorem squareSyzygy_minimal_completion (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : ∀ i ∈ (P₀), ((A) *ᵥ w) i = 3 * w i) :
    w ∈ (E) := by
  obtain ⟨v,⟨m,l⟩,_⟩ := squareSyzygy_minimal_extension h p q e w
  have b : w - v ∈ (E₁) := by
    refine ⟨fun i u => by rw [Pi.sub_apply,l i u,sub_self],?_⟩
    intro i u
    rw [eigenspaceE,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at m
    rw [Matrix.mulVec_sub,Pi.sub_apply,a i u,m,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mul_sub]
  rw [squareSyzygy_minimal_exclusion h p q e] at b
  rw [sub_eq_zero.mp (show w - v = 0 from b)]
  exact m

theorem squareSyzygy_minimal_reconstruction (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (b : x ∉ (P₀)) (c : y ∉ (P₀)) {w : V → ℚ}
    (l : ∀ i, i ∉ (P₀) → w i = if i = x then 1 else 0)
    (a : ∀ i ∈ (P₀), ((A) *ᵥ w) i = 3 * w i) :
    (A) y x = 3 * (if y = x then 1 else 0) - ∑ i ∈ G.neighborFinset y ∩ (P₀), w i := by
  have m := squareSyzygy_minimal_completion h p q e a
  rw [eigenspaceE,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at m
  have f := congrFun m y
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul,l y c,
    ← sum_filter_add_sum_filter_not (G.neighborFinset y) (· ∈ (P₀))] at f
  have d : (∑ i ∈ G.neighborFinset y with i ∉ (P₀), w i) = (A) y x := by
    calc
      _ = ∑ i ∈ G.neighborFinset y with i ∉ (P₀), if i = x then (1:ℚ) else 0 :=
        sum_congr rfl fun i u => l i (mem_filter.mp u).2
      _ = _ := by
        rw [sum_ite_eq',_root_.SimpleGraph.adjMatrix_apply]
        simp [b]
  rw [filter_mem_eq_inter,d] at f
  linarith

theorem squareSyzygy_minimal_rigid (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {G' : _root_.SimpleGraph V} [DecidableRel G'.Adj]
    (l : G'.IsSRGWith 99 14 1 2)
    (r : ∀ i ∈ (P₀), ∀ j, G.Adj i j ↔ G'.Adj i j) :
    G = G' := by
  have b : eigenspaceE G' ≤ eigenspaceE G := by
    intro w m
    refine squareSyzygy_minimal_completion h p q e ?_
    intro i u
    rw [eigenspaceE,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at m
    have d : G.neighborFinset i = G'.neighborFinset i := by
      ext j
      simp only [_root_.SimpleGraph.mem_neighborFinset,r i u j]
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,d,← _root_.SimpleGraph.adjMatrix_mulVec_apply,
      m,Pi.smul_apply,smul_eq_mul]
  have z : eigenspaceE G' = eigenspaceE G := Submodule.eq_of_le_of_finrank_eq b
    (by rw [finrank_eigenspaceE h,finrank_eigenspaceE l])
  ext y x
  by_cases a : x ∈ (P₀)
  · rw [G.adj_comm,G'.adj_comm]
    exact r x a y
  let f : V → ℚ := fun i => if i = x then 1 else 0
  obtain ⟨w,⟨m,d⟩,_⟩ := squareSyzygy_minimal_extension h p q e f
  have n : w ∈ eigenspaceE G' := z.symm ▸ m
  rw [eigenspaceE,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at m n
  have t := congrFun (m.trans n.symm) y
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,_root_.SimpleGraph.adjMatrix_mulVec_apply] at t
  have v : G.neighborFinset y ∩ (P₀) = G'.neighborFinset y ∩ (P₀) := by
    ext i
    rw [mem_inter,mem_inter,_root_.SimpleGraph.mem_neighborFinset,
      _root_.SimpleGraph.mem_neighborFinset,G.adj_comm,G'.adj_comm]
    exact and_congr_left fun u => r i u y
  have u (T : Finset V) : ∑ i ∈ T, w i = (∑ i ∈ T ∩ (P₀), w i) +
      (if x ∈ T then 1 else 0) := by
    rw [← sum_filter_add_sum_filter_not T (· ∈ (P₀)),filter_mem_eq_inter]
    refine congrArg₂ (· + ·) rfl ?_
    calc
      _ = ∑ i ∈ T with i ∉ (P₀), if i = x then (1:ℚ) else 0 :=
        sum_congr rfl fun i y => d i (mem_filter.mp y).2
      _ = _ := by rw [sum_ite_eq']; simp [a]
  rw [u,u (G'.neighborFinset y),v,add_right_inj] at t
  simp only [_root_.SimpleGraph.mem_neighborFinset] at t
  split_ifs at t <;> norm_num at t <;> tauto

end Conway99.Correspondence
