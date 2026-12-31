module

public import Conway99.SquareSyzygyCanonical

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

noncomputable def squareSyzygyFields (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  LinearMap.range (LinearMap.pi (squareSyzygyLift h H))

noncomputable def squareSyzygyStationary (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  LinearMap.ker (LinearMap.pi (fun i : ↥H => squareSyzygyFreeBlock h i.val))

lemma squareSyzygy_stationary (h : G.IsSRGWith 99 14 1 2) (H : Finset V) (f : ↥(squareSyzygyFree h) → ℚ) :
    f ∈ squareSyzygyStationary h H ↔ ∀ i ∈ H, squareSyzygyFreeBlock h i f = 0 := by
  rw [squareSyzygyStationary,LinearMap.mem_ker,funext_iff]
  exact ⟨fun p i m => p ⟨i,m⟩,fun p i => p _ i.2⟩

lemma squareSyzygy_stationary_sub (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    squareSyzygyStationary h H ≤ LinearMap.ker (squareSyzygyBlockTest h H) := by
  intro f p
  apply (squareSyzygy_block_test h H f).mpr
  intro i m
  rw [(squareSyzygy_stationary h H f).mp p i m]
  exact Submodule.zero_mem _

lemma squareSyzygy_lift_ker (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    LinearMap.ker (LinearMap.pi (squareSyzygyLift h H)) =
    (squareSyzygyStationary h H).comap (LinearMap.ker (squareSyzygyBlockTest h H)).subtype := by
  ext f
  rw [LinearMap.mem_ker,funext_iff,Submodule.mem_comap,squareSyzygy_stationary]
  exact ⟨fun p i m => (squareSyzygy_lift_zero ⟨i,m⟩ f).mp (p ⟨i,m⟩),
    fun p i => (squareSyzygy_lift_zero i f).mpr (p _ i.2)⟩

theorem squareSyzygy_fields_rank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (squareSyzygyFields h H) + finrank ℚ (squareSyzygyStationary h H) =
      squareSyzygyBlockFreedom h H := by
  have t := (LinearMap.pi (squareSyzygyLift h H)).finrank_range_add_finrank_ker
  rw [squareSyzygy_lift_ker,
    (Submodule.comapSubtypeEquivOfLe (squareSyzygy_stationary_sub h H)).finrank_eq] at t
  exact t

theorem squareSyzygy_stationary_full (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSyzygyStationary h univ) = squareSyzygyFreeFlat h := by
  rw [squareSyzygyFreeFlat,squareSyzygy_keep_flat h]
  have e : squareSyzygyStationary h univ = LinearMap.ker (LinearMap.pi (squareSyzygyFreeBlock h)) := by
    ext f
    rw [squareSyzygy_stationary,LinearMap.mem_ker,funext_iff]
    simp
  rw [e]

theorem squareSyzygy_fields_full (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSyzygyFields h univ) = squareSyzygyBlockChange h univ := by
  have a := squareSyzygy_fields_rank h univ
  rw [squareSyzygy_stationary_full h,squareSyzygy_free_split h] at a
  omega

end Conway99.Correspondence
