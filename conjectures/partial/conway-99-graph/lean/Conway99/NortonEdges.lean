module

public import Conway99.NortonChange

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

lemma norton_change_edge (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) (c : ℚ)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    T c X i j = c * X i j + (C₀ X k i + C₀ X k j) := by
  have w : Z₀ X ∈ skewEdges G := skew_proj.map_mem (C₀ X)
  have f := margin_edge h w e a b
  rw [margin_apply,Matrix.sub_apply,(boundary_signs h _).edge e,sub_zero,
    skew_apply w k i,pairCut_commute_edge m.1 a.symm,pairCut_commute_edge m.1 b.symm] at f
  rw [norton_change,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,f]
  ring

omit [DecidableEq V] in
lemma norton_expand (X : Matrix V V ℚ) (a b c d : V → ℚ) :
    F X ((4 : ℚ) • (a + b) + c) ((-3 : ℚ) • (a + b) + d) =
      -12 * F X (a + b) (a + b) + 4 * (F X a d + F X b d) -
      3 * (F X c a + F X c b) + F X c d := by
  simp only [pairCutForm,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,
    add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem norton_joint_edge (h : G.IsSRGWith 99 14 1 2) (p : X ∈ E₀)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    2 * D X i j = -T 23 X i j := by
  have m : X ∈ mixed G := p.2
  have d := (residue_extension_law h ((pairCut_extension_eq h).symm ▸ p)).2.1
  have f (i j : V) : C₀ X i j = 14 * B X i j - 7 * X i j :=
    congrArg (fun M => M i j) (norton_bracket m)
  rw [norton_joint,norton_product_edge h 4 e a b,norton_product_edge h (-3) e a b,
    norton_expand,norton_pair m d,norton_change_edge h m 23 e a b,f,f]
  simp only [pairCut_basis]
  have s : X.IsSymm := m.1
  linarith [pairCut_extended_triangle h p e a b,norton_diagonal m k,d k,
    norton_entry m i k,norton_entry m j k,s.apply i k,s.apply j k]

end Conway99.Correspondence
