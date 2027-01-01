module

public import Conway99.SquareSyzygyLocality

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
local notation "Z₀" => squareSyzygySlice G
local notation "Σ₀" => squareSyzygySide G
local notation "C₀" => squareSyzygyWedges G
local notation "S₀" => squareSyzygyEdgeSums G
local notation "N₁" => squareSyzygyNormalized G univ
local notation "D₂" => squareSyzygyDual G univ
variable {g : ↥(squareSyzygyTriples G) → ℚ}

lemma squareSyzygy_side_apply (g : Ω) (i j k : V) :
    (Σ₀) i j k g = ∑ u ∈ exterior G k i j, (δ₀) g {i,j,u} := rfl

lemma squareSyzygy_side_swap (g : Ω) (i j k : V) : (Σ₀) i j k g = (Σ₀) j i k g := by
  rw [squareSyzygy_side_apply,squareSyzygy_side_apply,exterior,erase_right_comm,exterior]
  simp_rw [insert_comm i j]

lemma squareSyzygy_side_rows (g : Ω) (e : G.Adj i j)
    (a : G.Adj i k) (b : G.Adj j k) :
    (Σ₀) i j k g = ((Z₀) i g * (A)) j k - (Z₀) i g j j - (Z₀) i g j i := by
  rw [← squareSyzygy_sum_rows _ b.symm a.symm e.symm,squareSyzygy_side_apply,
    exterior,erase_right_comm]
  rfl

theorem squareSyzygy_wing_gradient (h : G.IsSRGWith 99 14 1 2)
    (g : Ω) (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    2 * ((G₀) g i * (A)) j k = (Σ₀) i j k g - (Σ₀) i k j g := by
  rw [squareSyzygy_side_rows g e a b,squareSyzygy_side_rows g a e b.symm]
  exact squareSyzygy_edge h (squareSyzygy_slice_symm g i) b e.symm a.symm

theorem squareSyzygy_local_wedge (h : G.IsSRGWith 99 14 1 2)
    (p : (G₀) g i ∈ M) (s : SquareSyzygyLocal G i ((G₀) g i))
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    (C₀) g i j = (Σ₀) i k j g - (Σ₀) i j k g := by
  rw [squareSyzygy_wedges_signed h g e]
  change 2 * ((G₀) g i * (A)) j i = _
  rw [squareSyzygy_local_row h p s e a b,mul_neg,squareSyzygy_wing_gradient h g e a b,
    neg_sub]

theorem squareSyzygy_local_edge (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ D₂) (s : ∀ i, SquareSyzygyLocal G i ((G₀) g i))
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    (S₀) g i j = (Σ₀) i k j g + (Σ₀) j k i g - 2 * (Σ₀) i j k g := by
  have t (i : V) : (G₀) g i ∈ M := squareSyzygy_focus h p (mem_univ i)
  change (C₀) g i j + (C₀) g j i = _
  rw [squareSyzygy_local_wedge h (t i) (s i) e a b,
    squareSyzygy_local_wedge h (t j) (s j) e.symm b a,squareSyzygy_side_swap g j i]
  ring

theorem squareSyzygy_local_difference (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ D₂) (s : ∀ i, SquareSyzygyLocal G i ((G₀) g i))
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    (S₀) g i j - (S₀) g i k = 3 * (C₀) g i j := by
  have t : (G₀) g i ∈ M := squareSyzygy_focus h p (mem_univ i)
  rw [squareSyzygy_local_edge h p s e a b,squareSyzygy_local_edge h p s a e b.symm,
    squareSyzygy_side_swap g k j,squareSyzygy_local_wedge h t (s i) e a b]
  ring

end Conway99.Correspondence
