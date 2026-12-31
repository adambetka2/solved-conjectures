module

public import Conway99.SquareSyzygyExteriorSamples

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

theorem squareSyzygy_exterior_budget_bound (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    99 * m₀ + (B₀) ≤ 41923 + 40 * H.card + squareSyzygyExteriorResidual h H := by
  have b := squareSyzygy_exterior_blind_bound h
  have c := squareSyzygy_exterior_sample_bound h H
  omega

theorem squareSyzygy_exterior_high (h : G.IsSRGWith 99 14 1 2) (u : 551 ≤ m₀) :
    8666 + (B₀) ≤ squareSyzygyExteriorResidual h univ := by
  have a := squareSyzygy_exterior_budget_bound h univ
  rw [card_univ,h.card] at a
  omega

theorem squareSyzygy_exterior_obstruction (h : G.IsSRGWith 99 14 1 2) (u : 450 ≤ m₀)
    (s : H.card = 34) :
    27 + (B₀) ≤ squareSyzygyExteriorResidual h Hᶜ := by
  have a := squareSyzygy_exterior_budget_bound h Hᶜ
  rw [card_compl,h.card,s] at a
  omega

theorem squareSyzygy_exterior_supported (h : G.IsSRGWith 99 14 1 2) (u : 450 ≤ m₀)
    (s : H.card = 34) :
    ∃ Y : V → ↥(𝓜), Y ≠ 0 ∧ Y ∈ (𝓧) ∧ (∀ i, (Y i).val i ∈ (𝓔)) ∧
      ∀ i ∉ H, ∀ j, (Y i).val i j = 0 := by
  have b := squareSyzygy_exterior_obstruction h u s
  unfold squareSyzygyExteriorResidual at b
  let _ : AddCommGroup ↥(LinearMap.ker (squareSyzygyExteriorSamples h Hᶜ)) :=
    Module.addCommMonoidToAddCommGroup ℚ
  have n : Nontrivial ↥(LinearMap.ker (squareSyzygyExteriorSamples h Hᶜ)) :=
    Module.finrank_pos_iff.mp (by omega : 0 < finrank ℚ (LinearMap.ker
      (squareSyzygyExteriorSamples h Hᶜ)))
  obtain ⟨Y,a⟩ := exists_ne (0 : ↥(LinearMap.ker (squareSyzygyExteriorSamples h Hᶜ)))
  refine ⟨Y.val.val.val,?_,Y.val.val.property,
    (squareSyzygy_exterior_blind h _).mp Y.val.property,
    fun i m => (squareSyzygy_exterior_residual _).mp Y.property i (mem_compl.mpr m)⟩
  exact fun e => a (Subtype.ext (Subtype.ext (Subtype.ext e)))

end Conway99.Correspondence
