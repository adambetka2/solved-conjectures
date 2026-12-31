module

public import Conway99.SquareSyzygyAxisDefect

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
lemma squareSyzygy_weighted_equality (h : G.IsSRGWith 99 14 1 2) (w : V → ℤ)
    (n : ∀ i, 0 ≤ w i) (a : ∑ i, w i = 180)
    (d : ∀ i, 0 < w i → 3 * w i + 20 ≤ ∑ j ∈ G.neighborFinset i, w j) :
    ∀ i, ∑ j ∈ G.neighborFinset i, w j = 3 * w i + 20 := by
  let z : V → ℚ := fun i => w i
  have b : z ᵥ* (π₀) = (π₀) *ᵥ z := by rw [← Matrix.mulVec_transpose,projF_transpose]
  have e : z ⬝ᵥ ((π₀) *ᵥ z) ≤ 0 := by
    refine sum_nonpos ?_
    intro i _
    rcases (n i).eq_or_lt with l|l
    · simp [z,← l]
    refine mul_nonpos_of_nonneg_of_nonpos (by dsimp [z]; exact_mod_cast n i) ?_
    have r : 3 * (w i : ℚ) + 20 ≤ ((∑ j ∈ G.neighborFinset i, w j : ℤ) : ℚ) := by
      exact_mod_cast d i l
    rw [show z = fun i => (w i : ℚ) from rfl, squareSyzygy_weighted_apply,a]
    push_cast at r ⊢
    linarith
  have y : (π₀) *ᵥ z = 0 := by
    apply TriangleForest.eq_zero_of_dotProduct_self_eq_zero
    calc
      _ = z ⬝ᵥ ((π₀) *ᵥ ((π₀) *ᵥ z)) := by symm; rw [dotProduct_mulVec,b]
      _ = 0 := by
        rw [mulVec_mulVec,projF_mul_self h]
        exact le_antisymm e (squareSyzygy_weighted_nonneg h z)
  intro i
  have u := congrFun y i
  rw [show z = fun i => (w i : ℚ) from rfl,squareSyzygy_weighted_apply,a,Pi.zero_apply] at u
  push_cast at u
  have r : ((∑ j ∈ G.neighborFinset i, w j : ℤ) : ℚ) = 3 * (w i : ℚ) + 20 := by
    push_cast
    linarith
  exact_mod_cast r

theorem squareSyzygy_minimal_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    ∀ i, ∑ j ∈ G.neighborFinset i, (n₀) j = 3 * (n₀) i + 20 := by
  refine squareSyzygy_weighted_equality h (n₀) (fun _ => Int.natCast_nonneg _) e ?_
  intro i m
  refine squareSyzygy_load_minimum h p q ?_
  by_contra v
  rw [squareSyzygyLoad,squareSyzygy_empty_root v,card_empty] at m
  omega

end Conway99.Correspondence
