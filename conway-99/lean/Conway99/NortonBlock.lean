module

public import Conway99.PairCutTips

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

def nortonBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ :=
  (1 / 7 : ℚ) • (LinearMap.mulLeft ℚ (G.adjMatrix ℚ) + (4 : ℚ) • LinearMap.id)

local notation "B" => nortonBlock G

lemma norton_block (X : Matrix V V ℚ) :
    B X = (1 / 7 : ℚ) • (A * X + (4 : ℚ) • X) := rfl

omit [DecidableEq V] in
lemma norton_shift (m : X ∈ mixed G) : X * A = -(A * X) - X := by
  have t : shift G X = 0 := m.2
  rw [shift_apply,add_assoc] at t
  exact eq_sub_iff_add_eq.mpr (eq_neg_of_add_eq_zero_right t)

lemma norton_symmetrize (m : X ∈ mixed G) :
    B X + (B X)ᵀ = X := by
  rw [norton_block,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_mul,(show Xᵀ = X from m.1),TriangleForest.adjMatrix_transpose,
    norton_shift m]
  module

lemma norton_bracket (m : X ∈ mixed G) :
    C₀ X = (14 : ℚ) • B X - (7 : ℚ) • X := by
  rw [norton_block,commutator_apply,norton_shift m]
  module

lemma norton_left (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) :
    A * B X = (3 : ℚ) • B X := by
  have p := congrArg Matrix.transpose (shift_centered h m.2)
  rw [Matrix.transpose_mul,(show Xᵀ = X from m.1),Matrix.transpose_zero] at p
  have j : J * X = 0 := p
  rw [norton_block,Matrix.mul_smul,Matrix.mul_add,← Matrix.mul_assoc,
    adjMatrix_sq_rat h,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,j,smul_zero,Matrix.mul_smul]
  module

lemma norton_right (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G) :
    B X * A = (-4 : ℚ) • B X := by
  have s : B X + (B X)ᵀ = X := norton_symmetrize m
  have r := congrArg Matrix.transpose (norton_left h m)
  rw [Matrix.transpose_mul,TriangleForest.adjMatrix_transpose,Matrix.transpose_smul] at r
  have v := norton_shift m
  have e : B X * A + (3 : ℚ) • (B X)ᵀ = -(A * X) - X := by
    rw [← r,← Matrix.add_mul,s,v]
  have v' : (B X)ᵀ = X - B X := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans s)
  rw [v'] at e
  calc
    B X * A = -(A * X) - X - (3 : ℚ) • (X - B X) := eq_sub_iff_add_eq.mpr e
    _ = _ := by rw [norton_block]; module

end Conway99.Correspondence
