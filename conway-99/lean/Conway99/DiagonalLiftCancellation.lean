module

public import Conway99.DiagonalLiftSeparation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "B" => squareDual G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "D" => bracket G
local notation "C" => commutator G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "F₀" => boundaryTurnExterior G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "r₀" => boundaryTurnOrdered G H

variable {X Y W : Matrix V V ℚ}

local notation "F" => diagonalLiftFaces G
local notation "I₀" => diagonalLiftInactive G H
local notation "U" => diagonalLiftSpace G
local notation "P" => diagonalLiftPart G

variable {L : Finset (Finset V)} {d : Finset V → V × V}

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {X₁ X₂ Y₁ Y₂ : Matrix V V R}

local notation "K" => diagonalLiftKernel G H d L

local notation "d₀" => fun (n : ℕ) => finrank 𝔽 (diagonalLiftResidues G H d L n)
local notation "d₁" => fun (n : ℕ) => finrank 𝔽 (diagonalLiftResidues G H d (F₀) n)

variable {X₂' Y₂' W₂' : Matrix V V 𝔽} {w : V × V → 𝔽}

local notation "ι₀" => boundaryTurnEmbedding G H

local notation "F₁" => boundaryTurnExteriorPairs G H
local notation "Z₁" => boundaryTurnExteriorKernel G H

open TriangleForest Diagonal
local notation "A₀" => G.adjMatrix R
local notation "J₀" => Matrix.of (fun _ _ : V => (1 : R))

lemma diagonalLift_gradient (h : G.IsSRGWith 99 14 1 2) {W : Matrix V V R}
    (sy : W.IsSymm) (ed : ∀ ⦃i j⦄, G.Adj i j → ((2 : R) • (J₀ * W - W * J₀)) i j = 0) :
    (2 : R) • (J₀ * W - W * J₀) = 0 := by
  let f (i : V) := (2 : R) * ∑ j, W i j
  have v (i j : V) : ((2 : R) • (J₀ * W - W * J₀)) i j = f j - f i := by
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply,
      one_mul,mul_one,mul_sub,f]
    exact congrArg (fun z => 2 * z - 2 * ∑ k, W i k)
      (sum_congr rfl fun k _ => sy.apply _ _)
  have e {i j : V} (a : G.Adj i j) : f j = f i := sub_eq_zero.mp ((v i j).symm.trans (ed a))
  ext i j
  rw [v,Matrix.zero_apply,sub_eq_zero]
  by_cases n : i = j
  · rw [n]
  by_cases m : G.Adj i j
  · exact e m
  obtain ⟨u,v,q⟩ := circuit_of_across h (mem_across.mpr ⟨n,m⟩)
  exact (e q.2.2.2.1).trans (e q.2.2.1)

lemma diagonalLift_leftover (h : G.IsSRGWith 99 14 1 2)
    (sx : X₁.IsSymm) (sy : Y₁.IsSymm)
    (z : A₀ * X₁ + X₁ * A₀ + X₁ + (A₀ * Y₁ - Y₁ * A₀) = 0) :
    A₀ * Y₁ - Y₁ * A₀ = (2 : R) • (J₀ * (X₁ + Y₁) - (X₁ + Y₁) * J₀) := by
  let q := A₀ * Y₁ - Y₁ * A₀
  let p := A₀ * X₁ + X₁ * A₀ + X₁
  have s : pᵀ = p := by
    simp only [p,transpose_add,transpose_mul,sx.eq,(show (A₀).IsSymm from G.isSymm_adjMatrix).eq]
    rw [add_comm (X₁ * _)]
  have t : qᵀ = -q := by
    simp only [q,transpose_sub,transpose_mul,sy.eq,(show (A₀).IsSymm from G.isSymm_adjMatrix).eq]
    abel
  have a : p = -q := eq_neg_of_add_eq_zero_left z
  have b : q + q = 0 := by
    have e : pᵀ + qᵀ = 0 := by rw [← transpose_add,show p + q = 0 from z,transpose_zero]
    rw [s,t,← sub_eq_add_neg,sub_eq_zero] at e
    have k : p + q = 0 := z
    rwa [e] at k
  have d : q * A₀ + q * A₀ = 0 := by rw [← Matrix.add_mul,b,Matrix.zero_mul]
  change q = _
  rw [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,smul_add,
    ← diagonalLift_sum_law h,← diagonalLift_difference_law h]
  change q = A₀ * p - p * A₀ + (A₀ * q + q * A₀ + q)
  rw [a,Matrix.mul_neg,Matrix.neg_mul]
  calc
    q = q * A₀ + q * A₀ + q := by rw [d,zero_add]
    _ = _ := by abel

theorem diagonalLift_separate (h : G.IsSRGWith 99 14 1 2)
    (sx : X₁.IsSymm) (sy : Y₁.IsSymm)
    (di : ∀ i, Y₁ i i = 0) (ed : ∀ ⦃i j⦄, G.Adj i j → Y₁ i j = 0)
    (sq : ∀ ⦃i u j v⦄, circuit G i u j v → Y₁ i j = Y₁ u v) :
    A₀ * X₁ + X₁ * A₀ + X₁ + (A₀ * Y₁ - Y₁ * A₀) = 0 ↔
      A₀ * X₁ + X₁ * A₀ + X₁ = 0 ∧ A₀ * Y₁ = Y₁ * A₀ := by
  refine ⟨fun z => ?_,fun ⟨a,b⟩ => by rw [a,b,sub_self,add_zero]⟩
  have d := diagonalLift_leftover h sx sy z
  have w : (X₁ + Y₁).IsSymm := by rw [Matrix.IsSymm,transpose_add,sx.eq,sy.eq]
  have e : A₀ * Y₁ - Y₁ * A₀ = 0 := by
    refine d.trans (diagonalLift_gradient h w fun i j a => ?_)
    rw [← d]
    exact diagonalLift_vanish_edge h sy di ed sq a
  exact ⟨by rwa [e,add_zero] at z,sub_eq_zero.mp e⟩

end Conway99.Correspondence
