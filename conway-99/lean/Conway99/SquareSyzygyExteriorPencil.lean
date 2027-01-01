module

public import Conway99.SquareSyzygyExteriorLimits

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

open TriangleForest
local notation "𝓧" => squareSyzygyExteriorFields G
local notation "A" => G.adjMatrix ℚ
local notation "π₀" => projF G
local notation "𝓕" => eigenspaceF G
local notation "𝓔" => eigenspaceE G

variable {h : G.IsSRGWith 99 14 1 2}

noncomputable def squareSyzygyExteriorPencil (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    (Fin n → V → ℚ) →ₗ[ℚ] ↥(LinearMap.ker (squareSyzygyExteriorRoot h)) →ₗ[ℚ]
      (Fin n → ↥(𝓜)) where
  toFun w := squareSyzygyExteriorTests h w
  map_add' w u := by
    apply LinearMap.ext
    intro Y
    funext j
    change ∑ i, (w j i + u j i) • Y.val.val i =
      (∑ i, w j i • Y.val.val i) + ∑ i, u j i • Y.val.val i
    simp only [add_smul,sum_add_distrib]
  map_smul' c w := by
    apply LinearMap.ext
    intro Y
    funext j
    change ∑ i, (c * w j i) • Y.val.val i = c • ∑ i, w j i • Y.val.val i
    simp only [mul_smul,Finset.smul_sum]

def SquareSyzygyExteriorMax (h : G.IsSRGWith 99 14 1 2) {n : ℕ} (w : Fin n → V → ℚ) :=
  ∀ s : Fin n → V → ℚ, finrank ℚ (LinearMap.range (squareSyzygyExteriorTests h s)) ≤
    finrank ℚ (LinearMap.range (squareSyzygyExteriorTests h w))

theorem squareSyzygy_exterior_max (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    ∃ w : Fin n → V → ℚ, SquareSyzygyExteriorMax h w :=
  squareSyzygy_weight_regular (squareSyzygyExteriorPencil h n)

theorem SquareSyzygyExteriorMax.prescribe {n : ℕ} {w : Fin n → V → ℚ}
    (p : SquareSyzygyExteriorMax h w)
    {Y : ↥(LinearMap.ker (squareSyzygyExteriorRoot h))}
    (a : Y ∈ LinearMap.ker (squareSyzygyExteriorTests h w)) (i : V) (j : Fin n) :
    ∃ Z : ↥(LinearMap.ker (squareSyzygyExteriorRoot h)),
      ∀ k, (∑ x, w k x • Z.val.val x) = if k = j then Y.val.val i else 0 := by
  let s : Fin n → V → ℚ := fun k x => if k = j ∧ x = i then 1 else 0
  obtain ⟨Z,b⟩ := squareSyzygy_weight_expansion (squareSyzygyExteriorPencil h n) w p a s
  refine ⟨Z,fun k => ?_⟩
  have t : (∑ x, w k x • Z.val.val x) = ∑ x, s k x • Y.val.val x := congrFun b k
  rw [t]
  by_cases e : k = j
  · simp [s,e]
  simp [s,e]

end Conway99.Correspondence
