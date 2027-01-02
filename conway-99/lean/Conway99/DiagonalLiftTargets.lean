module

public import Conway99.DiagonalLiftReduction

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

theorem diagonalLift_modular_cost (h : G.IsSRGWith 99 14 1 2) (n : ℕ) :
    2 * m₀ + (Z₀).card ≤ 2012 + L.card + (d₀) n := by
  exact le_trans (diagonalLift_cost (H:=H) h d L)
    (Nat.add_le_add_left (diagonalLift_reduction h n) _)

theorem diagonalLift_selective (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) (n : ℕ) :
    4 * m₀ + r₀ ≤ 1504 + 2 * (L.card + (d₀) n) := by
  have a := diagonalLift_modular_cost (H:=H) (d:=d) (L:=L) h n
  have b := boundaryTurn_active_crossing h t
  omega

theorem diagonalLift_upper (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) (n : ℕ)
    (e : 2 * (L.card + (d₀) n) ≤ 699 + r₀) : m₀ ≤ 550 := by
  have a := diagonalLift_selective (d:=d) (L:=L) h t n
  omega

theorem diagonalLift_crossing (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) (n : ℕ)
    (e : 2 * (L.card + (d₀) n) ≤ 295 + r₀) : m₀ < 450 := by
  have a := diagonalLift_selective (d:=d) (L:=L) h t n
  omega

theorem diagonalLift_exterior (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) (n : ℕ) :
    16 * m₀ + 7 * r₀ ≤ 7816 + 8 * (d₁) n := by
  have a := diagonalLift_selective (d:=d) (L:=F₀) h t n
  have b := boundaryTurn_exterior_count h t
  omega

theorem diagonalLift_exterior_upper (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) (n : ℕ)
    (e : 8 * (d₁) n ≤ 999 + 7 * r₀) : m₀ ≤ 550 := by
  have a := diagonalLift_exterior (d:=d) h t n
  omega

theorem diagonalLift_uniform (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) (n : ℕ)
    (e : (d₁) n ≤ 124) : m₀ ≤ 550 := by
  apply diagonalLift_exterior_upper (d:=d) h t n
  omega

end Conway99.Correspondence
