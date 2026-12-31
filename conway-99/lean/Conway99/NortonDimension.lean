module

public import Conway99.NortonKernel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "H" => pairCutPair
local notation "Z₀" => pairCutProbe G

local notation "B" => nortonBlock G
local notation "U" => nortonProduct G
local notation "D" => nortonJoint G
local notation "T" => nortonChange G
local notation "K" => nortonKernel G

noncomputable def nortonRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank ℚ ((mixed G).map (nortonJoint G))

theorem norton_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (K) = finrank ℚ (squareSpace G) := by
  have a : Function.Injective ((T 23).domRestrict (K)) := by
    intro X Y e
    let x : ↥(E₀) := ⟨X.val,norton_extended h X.property⟩
    let y : ↥(E₀) := ⟨Y.val,norton_extended h Y.property⟩
    have q : x = y := norton_change_injective (G := G) (by norm_num : (0 : ℚ) < 23)
      (a₁ := x) (a₂ := y) e
    have f : x.val = y.val := congrArg Subtype.val q
    exact Subtype.ext f
  rw [← norton_square_image h,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj a]

theorem norton_rank (h : G.IsSRGWith 99 14 1 2) :
    nortonRank G + finrank ℚ (squareSpace G) = 2376 := by
  rw [← norton_dimension h,← mixed_dimension h]
  exact restrict_rank (mixed G) (D)

theorem norton_targets (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ finrank ℚ (squareSpace G) ↔ nortonRank G ≤ 1926) ∧
    (finrank ℚ (squareSpace G) ≤ 550 ↔ 1826 ≤ nortonRank G) ∧
    (finrank ℚ (squareSpace G) < 450 ↔ 1927 ≤ nortonRank G) := by
  have p := norton_rank h
  omega

end Conway99.Correspondence
