module

public import Conway99.SquareSyzygyLoadMinimum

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

lemma squareSyzygy_weighted_apply (w : V → ℤ) (i : V) :
    ((π₀) *ᵥ (fun j => (w j : ℚ))) i =
      (1/7 : ℚ) * (3 * (w i : ℚ) - ((∑ j ∈ G.neighborFinset i, w j : ℤ) : ℚ) +
        ((∑ j, w j : ℤ) : ℚ) / 9) := by
  let v : V → ℚ := fun j => w j
  have t : (G.adjMatrix ℚ *ᵥ v) i = ((∑ j ∈ G.neighborFinset i, w j : ℤ) : ℚ) := by
    change (∑ j, (G.adjMatrix ℚ) i j * v j) = _
    simp only [_root_.SimpleGraph.adjMatrix_apply,ite_mul,one_mul,zero_mul,← sum_filter,
      ← _root_.SimpleGraph.neighborFinset_eq_filter,Int.cast_sum,v]
  have u : (TriangleForest.onesMatrix V *ᵥ v) i = ((∑ j, w j : ℤ) : ℚ) := by
    change (∑ j, (1 : ℚ) * v j) = _
    simp [v]
  change ((π₀) *ᵥ v) i = _
  rw [projF,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.smul_mulVec]
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,t,u]
  dsimp only [v]
  ring

lemma squareSyzygy_weighted_nonneg (h : G.IsSRGWith 99 14 1 2) (v : V → ℚ) :
    0 ≤ v ⬝ᵥ ((π₀) *ᵥ v) := by
  have b : v ᵥ* (π₀) = (π₀) *ᵥ v := by rw [← Matrix.mulVec_transpose,projF_transpose]
  calc
    0 ≤ ((π₀) *ᵥ v) ⬝ᵥ ((π₀) *ᵥ v) := TriangleForest.dotProduct_self_nonneg _
    _ = v ⬝ᵥ ((π₀) *ᵥ ((π₀) *ᵥ v)) := by symm; rw [dotProduct_mulVec,b]
    _ = v ⬝ᵥ ((π₀) *ᵥ v) := by rw [mulVec_mulVec,projF_mul_self h]

theorem squareSyzygy_weighted_bound (h : G.IsSRGWith 99 14 1 2) (w : V → ℤ) (d : ℤ)
    (n : ∀ i, 0 ≤ w i) (a : ∃ i, 0 < w i)
    (v : ∀ i, 0 < w i → 3 * w i + d ≤ ∑ j ∈ G.neighborFinset i, w j) :
    9 * d ≤ ∑ i, w i := by
  by_contra! e
  have c : ∀ i, 0 < w i → ((π₀) *ᵥ (fun j => (w j : ℚ))) i < 0 := by
    intro i b
    rw [squareSyzygy_weighted_apply]
    have l : ((∑ i, w i : ℤ) : ℚ) < 9 * (d : ℚ) := by exact_mod_cast e
    have r : 3 * (w i : ℚ) + (d : ℚ) ≤ ((∑ j ∈ G.neighborFinset i, w j : ℤ) : ℚ) := by
      exact_mod_cast v i b
    linarith
  let z : V → ℚ := fun i => w i
  have m : z ⬝ᵥ ((π₀) *ᵥ z) < 0 := by
    refine sum_neg' ?_ ?_
    · intro i _
      rcases (n i).eq_or_lt with l|l
      · rw [show z i = 0 by simp [z,← l],zero_mul]
      exact (mul_neg_of_pos_of_neg (show 0 < z i from by dsimp [z]; exact_mod_cast l) (c i l)).le
    obtain ⟨i,b⟩ := a
    exact ⟨i,mem_univ i,mul_neg_of_pos_of_neg (show 0 < z i from by dsimp [z]; exact_mod_cast b) (c i b)⟩
  exact (not_lt_of_ge (squareSyzygy_weighted_nonneg h z)) m

end Conway99.Correspondence
