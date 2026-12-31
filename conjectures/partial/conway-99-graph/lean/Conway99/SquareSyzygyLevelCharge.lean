module

public import Conway99.SquareSyzygyGridRows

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

variable {S : Finset V}

variable {h : G.IsSRGWith 99 14 1 2}
local notation "b₀" => squareSyzygyFreeSize h g t
local notation "q₀" => squareSyzygyGridSize G g t

noncomputable def squareSyzygyDebit (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : ℤ :=
  max (540 - 12 * squareSyzygyFreeSize h g t - squareSyzygyOrderedSize G g t -
    12 * squareSyzygyGridSize G g t) 0

noncomputable def squareSyzygyCredit (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : ℤ :=
  max (12 * squareSyzygyFreeSize h g t + squareSyzygyOrderedSize G g t - 540) 0

local notation "J₀" => squareSyzygyDebit h g t

lemma squareSyzygy_level_charge (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    540 + squareSyzygyCredit h g t ≤
      12 * squareSyzygyFreeSize h g t + squareSyzygyOrderedSize G g t +
      12 * squareSyzygyGridSize G g t + squareSyzygyDebit h g t := by
  have a := squareSyzygy_grid_size_nonneg g t
  unfold squareSyzygyCredit squareSyzygyDebit
  omega

lemma squareSyzygy_debit_off_grid (p : g ∈ LinearMap.ker (G₀)) (d : 0 < J₀) :
    SquareSyzygyOffGrids G g t := by
  by_contra q
  have n := squareSyzygy_grid_level h p q
  have l := squareSyzygy_grid_le_order g t
  have r := squareSyzygy_ordered_free h g t
  unfold squareSyzygyDebit at d
  omega

theorem squareSyzygy_debit_small (p : g ∈ LinearMap.ker (G₀)) (d : 0 < J₀) :
    b₀ < 45 ∧ o₀ < 180 ∧ p₀ < 45 ∧ 6 * J₀ + p₀ * (117 - p₀) ≤ 3240 := by
  have q := squareSyzygy_debit_off_grid p d
  have n := squareSyzygy_support_repeat h p q
  have l := squareSyzygy_ordered_free h g t
  have r := squareSyzygy_support_order h p t
  have a := squareSyzygy_grid_size_nonneg g t
  unfold squareSyzygyDebit at d ⊢
  omega

theorem squareSyzygy_debit_repeat (p : g ∈ LinearMap.ker (G₀)) (d : 0 < J₀) (n : 0 < o₀) :
    ∃ i j k, (L₀) i j k ∧ SquareSyzygyMatched G i j k ∧ 8 ≤ ((R₀) i).card := by
  by_contra! e
  have l := (squareSyzygy_debit_small p d).2.2.1
  have u := squareSyzygy_debit_off_grid p d
  have b : SquareSyzygySparse G g t := fun i j k s m =>
    s.root_single h p (e i j k s (squareSyzygy_matched_iff.mpr m))
  obtain ⟨i,m,v⟩ := squareSyzygy_label_short h p ((squareSyzygy_label_nonempty h p).mpr n)
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  have a := v j k s
  rw [Diagonal.turn_symm h j k i,Diagonal.turn_symm h k j i] at a
  have w : ¬ 0 < Diagonal.turn G j i k := fun z =>
    u _ _ _ s.flip (s.flip.sparse_grid h p b z).1
  have y : ¬ 0 < Diagonal.turn G k i j := fun z =>
    u _ _ _ s.swap.flip (s.swap.flip.sparse_grid h p b z).1
  omega

end Conway99.Correspondence
