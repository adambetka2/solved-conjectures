module

public import Conway99.SquareSyzygySkew

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

local notation "R" => LinearMap.ker (squareSyzygyMap G univ (U))
local notation "ι" => squareSyzygyAt (univ : Finset V) (U)
variable {f : V → ℚ}


variable {Y : LinearMap.ker (squareSyzygyMap G univ (modeImage G))}
local notation "ρ" => squareSyzygyRows G f
local notation "π₁" => squareSyzygySkew G f

lemma squareSyzygy_cyclic (h : G.IsSRGWith 99 14 1 2)
    (Y : LinearMap.ker (squareSyzygyMap G univ (modeImage G))) (i j k : V) :
    (ι) i Y.val j k + (ι) j Y.val k i + (ι) k Y.val i j = 0 :=
  (squareSyzygy_kernel h (squareSyzygy_mode h)).mp Y.property i j k

theorem squareSyzygy_contraction (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ)
    (Y : LinearMap.ker (squareSyzygyMap G univ (modeImage G))) (i j : V) :
    squareSyzygyRows G f Y i j + squareSyzygyRows G f Y j i +
      ∑ k, f k * (ι) k Y.val i j = 0 := by
  simp only [squareSyzygyRows,Matrix.of_apply,← sum_add_distrib]
  apply sum_eq_zero
  intro k _
  have s := squareSyzygy_local (squareSyzygy_mode h) Y.val j
  rw [← s.symm.apply i k,← mul_add,← mul_add,squareSyzygy_cyclic h,mul_zero]

theorem squareSyzygy_invisible (h : G.IsSRGWith 99 14 1 2)
    (e : Y ∈ LinearMap.ker (π₁)) :
    ρ Y = (-1/2 : ℚ) • ∑ k, f k • (ι) k Y.val := by
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  have s := (squareSyzygy_skew_ker.mp e).apply i j
  linarith only [s, squareSyzygy_contraction h f Y i j]

theorem squareSyzygy_invisible_mode (h : G.IsSRGWith 99 14 1 2)
    (e : Y ∈ LinearMap.ker (π₁)) : ρ Y ∈ U := by
  rw [squareSyzygy_invisible h e]
  exact (U).smul_mem _ ((U).sum_mem fun k _ => (U).smul_mem _ (squareSyzygy_member Y.val k))

theorem squareSyzygy_invisible_kills (h : G.IsSRGWith 99 14 1 2)
    (e : Y ∈ LinearMap.ker (π₁)) : ρ Y *ᵥ f = 0 := by
  funext i
  have b : ∑ j, f j * (∑ k, f k * (ι) k Y.val i j) = ∑ k, f k * ρ Y k i := by
    simp only [squareSyzygyRows,Matrix.of_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have d : ∑ j, f j * (ρ Y i j + ρ Y j i + ∑ k, f k * (ι) k Y.val i j) = 0 :=
    sum_eq_zero fun j _ => by rw [squareSyzygy_contraction h,mul_zero]
  simp only [mul_add,sum_add_distrib] at d
  rw [b] at d
  have l : ∑ j, f j * ρ Y j i = ∑ j, f j * ρ Y i j :=
    sum_congr rfl fun j _ => by rw [(squareSyzygy_skew_ker.mp e).apply i j]
  rw [l] at d
  change (∑ j, ρ Y i j * f j) = 0
  rw [sum_congr rfl (fun j (_ : j ∈ (univ : Finset V)) => mul_comm (ρ Y i j) (f j))]
  linarith only [d]

theorem squareSyzygy_all_weights (h : G.IsSRGWith 99 14 1 2)
    (e : ∀ f : V → ℚ, Y ∈ LinearMap.ker (squareSyzygySkew G f)) : Y = 0 := by
  have s (i j k : V) : (ι) i Y.val j k = (ι) j Y.val i k := by
    have d := (squareSyzygy_skew_ker.mp (e (Pi.single k 1))).apply j i
    simpa [squareSyzygyRows,Pi.single_apply] using d
  have t := squareSyzygy_local (squareSyzygy_mode h) Y.val
  apply Subtype.ext
  funext i
  apply Subtype.ext
  ext j k
  have d := squareSyzygy_cyclic h Y i.val j k
  rw [(t j).symm.apply i.val k, ← s i.val j k,s k i.val j,(t i.val).symm.apply j k] at d
  have v : (ι) i.val Y.val j k = 0 := by linarith only [d]
  change ((if a : i.val ∈ (univ : Finset V) then (Y.val ⟨_,a⟩).val else 0) : Matrix V V ℚ) j k = 0 at v
  rw [dite_eq_left i.property] at v
  exact v

end Conway99.Correspondence
