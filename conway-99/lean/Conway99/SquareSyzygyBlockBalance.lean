module

public import Conway99.SquareSyzygyBlockTest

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

variable {h : G.IsSRGWith 99 14 1 2}
local notation "T" => squareSyzygyTriples G

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ}

noncomputable def squareSyzygyLossOf {P Q : Type*} [AddCommGroup P] [Module ℚ P]
    [AddCommMonoid Q] [Module ℚ Q] (f : P →ₗ[ℚ] Q) : ℕ :=
  let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup ℚ
  finrank ℚ (Q ⧸ LinearMap.range f)

lemma squareSyzygy_loss_of {P Q : Type*} [AddCommGroup P] [Module ℚ P]
    [AddCommMonoid Q] [Module ℚ Q] [Module.Finite ℚ P] [Module.Finite ℚ Q]
    (f : P →ₗ[ℚ] Q) :
    squareSyzygyLossOf f + finrank ℚ P = finrank ℚ Q + finrank ℚ (LinearMap.ker f) := by
  let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup ℚ
  rw [← f.finrank_range_add_finrank_ker,← add_assoc]
  exact congrArg (· + finrank ℚ (LinearMap.ker f)) (LinearMap.range f).finrank_quotient_add_finrank

noncomputable def squareSyzygyBlockLoss (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  squareSyzygyLossOf (squareSyzygyBlockTest h H)

noncomputable def squareSyzygyBlockFreedom (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  finrank ℚ (LinearMap.ker (squareSyzygyBlockTest h H))

local notation "m₀" => finrank ℚ (squareSpace G)

theorem squareSyzygy_block_balance (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    H.card * m₀ + squareSyzygyBlockLoss h H + 139986 =
      H.card * 1918 + squareSyzygyBlockFreedom h H := by
  have a := squareSyzygy_loss_of (squareSyzygyBlockTest h H)
  have c := squareSyzygy_cokernel_total h H
  rw [finrank_pi,Fintype.card_coe,squareSyzygy_free_count h] at a
  unfold squareSyzygyBlockFreedom squareSyzygyBlockLoss
  omega

theorem squareSyzygy_block_full (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + squareSyzygyBlockLoss h univ =
      49896 + squareSyzygyBlockFreedom h univ := by
  have k := squareSyzygy_block_balance h univ
  rw [card_univ,h.card] at k
  omega

theorem squareSyzygy_block_targets (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ m₀ ↔ squareSyzygyBlockLoss h univ ≤ 5444 + squareSyzygyBlockFreedom h univ) ∧
    (m₀ ≤ 550 ↔ squareSyzygyBlockFreedom h univ ≤ 4652 + squareSyzygyBlockLoss h univ) := by
  have t := squareSyzygy_block_full h
  omega

theorem squareSyzygy_block_below (h : G.IsSRGWith 99 14 1 2) (p : H.card = 93) :
    m₀ < 450 ↔ squareSyzygyBlockFreedom h H ≤ 3461 + squareSyzygyBlockLoss h H := by
  have t := squareSyzygy_block_balance h H
  rw [p] at t
  omega

theorem squareSyzygy_block_split (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    H.card * m₀ + squareSyzygyBlockLoss h H + 139986 =
      H.card * 1918 + finrank ℚ ((LinearMap.ker (squareSyzygyBlockTest h H)).map
        (LinearMap.pi (squareSyzygyFreeBlock h))) +
      finrank ℚ (LinearMap.ker (LinearMap.pi (squareSyzygyFreeBlock h))) := by
  have d : LinearMap.ker (LinearMap.pi (squareSyzygyFreeBlock h)) ≤
      LinearMap.ker (squareSyzygyBlockTest h H) := by
    intro f m
    apply (squareSyzygy_block_test h H f).mpr
    intro i _
    have k : squareSyzygyFreeBlock h i f = 0 := congrFun (LinearMap.mem_ker.mp m) i
    rw [k]
    exact Submodule.zero_mem _
  have f := restrict_rank (LinearMap.ker (squareSyzygyBlockTest h H))
    (LinearMap.pi (squareSyzygyFreeBlock h))
  rw [inf_eq_right.mpr d] at f
  rw [squareSyzygy_block_balance h,add_assoc,f]
  rfl

end Conway99.Correspondence
