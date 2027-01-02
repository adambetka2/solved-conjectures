module

public import Conway99.SquareSyzygyLevelSize
public import Conway99.FarVertices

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
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)
local notation "δ₀" => squareSyzygyExtend G

noncomputable def squareSyzygyLevelWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (w : V → V → V → ℤ) :=
  ∑ i, ∑ j ∈ across G i, ∑ k ∈ far G i j,
    if squareSyzygyExtend G g {i,j,k} = t then w i j k else 0

def squareSyzygyClosed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :=
  Diagonal.closed (Diagonal.turn G i j k) (Diagonal.turn G j i k) (Diagonal.turn G k i j)

noncomputable def squareSyzygyGridSize (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :=
  squareSyzygyLevelWeight G g t (squareSyzygyClosed G)

lemma squareSyzygy_grid_size_nonneg (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    0 ≤ squareSyzygyGridSize G g t := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold squareSyzygyClosed Diagonal.closed
  exact ite_nonneg (ite_nonneg (by norm_num) le_rfl) le_rfl

theorem squareSyzygy_level_weight_sum (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (w : V → V → V → ℤ) :
    ∑ t ∈ squareSyzygyValues h g, squareSyzygyLevelWeight G g t w =
      ∑ i, ∑ j ∈ across G i, ∑ k ∈ far G i j, w i j k := by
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
  simp [squareSyzygy_value_at h g m n]

theorem squareSyzygy_grid_size_sum (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) :
    ∑ t ∈ squareSyzygyValues h g, squareSyzygyGridSize G g t =
      36 * (Diagonal.grids G).card :=
  (squareSyzygy_level_weight_sum h g (squareSyzygyClosed G)).trans (Diagonal.grid_count h)

theorem squareSyzygy_ordered_total (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) :
    ∑ t ∈ squareSyzygyValues h g, squareSyzygyOrderedSize G g t = 424116 := by
  simp_rw [squareSyzygy_ordered_sum]
  have a := squareSyzygy_level_weight_sum h g (fun _ _ _ => 1)
  unfold squareSyzygyLevelWeight at a
  rw [a]
  have b (i : V) (j : V) (m : j ∈ across G i) : (∑ _ ∈ far G i j, (1:ℤ)) = 51 := by
    simp [Diagonal.far_size h m]
  simp_rw [sum_congr rfl (b _)]
  simp [Diagonal.count_across h,h.card]

end Conway99.Correspondence
