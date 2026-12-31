module

public import Conway99.SquareSyzygyExteriorExtension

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

variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

lemma squareSyzygy_exterior_occurs (h : G.IsSRGWith 99 14 1 2) (f : Ω) (l : t ∈ univ.image f) :
    (squareSyzygyLabels G (squareSyzygyExteriorExtend f) t).Nonempty := by
  obtain ⟨S,_,rfl⟩ := mem_image.mp l
  obtain ⟨i,j,k,b,e⟩ := squareSyzygy_mem_outer.mp S.property
  refine ⟨i,squareSyzygy_label.mpr ⟨j,k,b.1,b.2.1,?_⟩⟩
  rw [← e,squareSyzygy_exterior_extend h,squareSyzygy_exterior_pad]

theorem squareSyzygy_exterior_level_bound (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (a : (squareSyzygyLabels G g t).Nonempty) :
    2160 + squareSyzygyLevelWeight G g t (squareSyzygyTurnSaving G) ≤
      12 * squareSyzygyOrderedSize G g t + 45 * squareSyzygyGridSize G g t := by
  have v := squareSyzygy_saving_order (g:=g) (t:=t) h
  have d := squareSyzygy_grid_size_nonneg g t
  have e := squareSyzygy_grid_le_order g t
  by_cases q : SquareSyzygyOffGrids G g t
  · have l := squareSyzygy_saving_outer h p q a
    omega
  have c := squareSyzygy_grid_level h p q
  omega

theorem squareSyzygy_exterior_weight (h : G.IsSRGWith 99 14 1 2)
    (f : Ω) (w : V → V → V → ℤ) :
    ∑ t ∈ univ.image f, squareSyzygyLevelWeight G (squareSyzygyExteriorExtend f) t w =
      ∑ t ∈ squareSyzygyValues h (squareSyzygyExteriorExtend f),
        squareSyzygyLevelWeight G (squareSyzygyExteriorExtend f) t w := by
  rw [squareSyzygy_level_weight_sum]
  unfold squareSyzygyLevelWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j m
  rw [sum_comm]
  apply sum_congr rfl
  intro k n
  have e : squareSyzygyExtend G (squareSyzygyExteriorExtend f) {i,j,k} ∈ univ.image f := by
    let S : ↥(W₀) := ⟨{i,j,k},squareSyzygy_exterior_root.mpr
      (squareSyzygy_exterior_level.mpr ⟨m,n⟩)⟩
    exact mem_image.mpr ⟨S,mem_univ _,((squareSyzygy_exterior_extend h f S.val).trans
      (squareSyzygy_exterior_pad f S)).symm⟩
  rw [sum_ite_eq,ite_eq_left e]

end Conway99.Correspondence
