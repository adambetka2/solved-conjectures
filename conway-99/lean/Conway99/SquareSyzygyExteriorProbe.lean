module

public import Conway99.SquareSyzygyExteriorObstruction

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

noncomputable def squareSyzygyExteriorProbe (h : G.IsSRGWith 99 14 1 2)
    (w : V → ℚ) : ↥(LinearMap.ker (squareSyzygyExteriorRoot h)) →ₗ[ℚ] ↥(𝓜) where
  toFun Y := ∑ i, w i • Y.val.val i
  map_add' Y Z := by
    change ∑ i, w i • (Y.val.val i + Z.val.val i) = _
    simp only [smul_add,sum_add_distrib]
  map_smul' c Y := by
    change ∑ i, w i • c • Y.val.val i = c • ∑ i, w i • Y.val.val i
    rw [Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

noncomputable def squareSyzygyExteriorTests (h : G.IsSRGWith 99 14 1 2) {n : ℕ}
    (w : Fin n → V → ℚ) :
    ↥(LinearMap.ker (squareSyzygyExteriorRoot h)) →ₗ[ℚ] (Fin n → ↥(𝓜)) :=
  LinearMap.pi fun j => squareSyzygyExteriorProbe h (w j)

noncomputable def squareSyzygyExteriorMiss (h : G.IsSRGWith 99 14 1 2) {n : ℕ}
    (w : Fin n → V → ℚ) := finrank ℚ (LinearMap.ker (squareSyzygyExteriorTests h w))

theorem squareSyzygy_exterior_miss {n : ℕ} (w : Fin n → V → ℚ)
    (Y : ↥(LinearMap.ker (squareSyzygyExteriorRoot h))) :
    Y ∈ LinearMap.ker (squareSyzygyExteriorTests h w) ↔
      ∀ j, (∑ i, w j i • Y.val.val i) = 0 := by
  rw [LinearMap.mem_ker,funext_iff]
  rfl

theorem squareSyzygy_exterior_probes (h : G.IsSRGWith 99 14 1 2) {n : ℕ}
    (w : Fin n → V → ℚ) :
    99 * m₀ + (B₀) ≤ 41923 + n * m₀ + squareSyzygyExteriorMiss h w := by
  have a := squareSyzygy_exterior_blind_bound h
  have b := squareSyzygy_exterior_rank_nullity (squareSyzygyExteriorTests h w)
  have c := Submodule.finrank_le (LinearMap.range (squareSyzygyExteriorTests h w))
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at c
  unfold squareSyzygyExteriorMiss
  unfold squareSyzygyExteriorBlind at a
  omega

theorem squareSyzygy_exterior_one (h : G.IsSRGWith 99 14 1 2) (w : V → ℚ) :
    98 * m₀ + (B₀) ≤ 41923 + finrank ℚ (LinearMap.ker (squareSyzygyExteriorProbe h w)) := by
  have a := squareSyzygy_exterior_blind_bound h
  have b := squareSyzygy_exterior_rank_nullity (squareSyzygyExteriorProbe h w)
  have c := Submodule.finrank_le (LinearMap.range (squareSyzygyExteriorProbe h w))
  unfold squareSyzygyExteriorBlind at a
  omega

end Conway99.Correspondence
