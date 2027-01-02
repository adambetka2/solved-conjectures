module

public import Conway99.SquareSyzygyMarks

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

local notation "π₀" => signProjection G
local notation "Σ₀" => squareSyzygySide G

variable {W : Matrix V V ℚ}

local notation "L₁" => squareSyzygyAt H (U)

local notation "Θ" => squareSyzygyCorrect G
local notation "Δ" => squareSyzygyPath G

local notation "D₀" => Face G → ℚ × ℚ × ℚ

theorem squareSyzygy_three_zero (h : G.IsSRGWith 99 14 1 2)
    (C : Corners G) : LinearMap.range (B₁) ≤ LinearMap.ker (squareSyzygyThree C) := by
  rintro _ ⟨X,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext s
  obtain ⟨e,a,b⟩ := C.sides s
  simp only [squareSyzygyThree,LinearMap.pi_apply,LinearMap.prod_apply,Function.prod]
  rw [squareSyzygy_correct_zero h b e.symm a.symm X,
    squareSyzygy_correct_zero h a.symm b.symm e X,squareSyzygy_correct_zero h e a b X]
  rfl

theorem squareSyzygy_three_rank (h : G.IsSRGWith 99 14 1 2)
    (C : Corners G) : finrank ℚ (LinearMap.range (squareSyzygyThree C)) = 693 := by
  rw [LinearMap.range_eq_top.mpr (squareSyzygy_three_surjective h C),
    finrank_top,finrank_pi_fintype,sum_const,card_univ,face_count h,
    smul_eq_mul,finrank_prod,finrank_prod,finrank_self]

theorem squareSyzygy_three_corank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    693 ≤ squareSyzygyCorank G H := by
  obtain ⟨c⟩ := corners_exist G
  have a := (squareSyzygyThree c).finrank_range_add_finrank_ker
  rw [squareSyzygy_three_rank h c] at a
  have b := (LinearMap.range (squareSyzygyMap G H (U))).finrank_quotient_add_finrank
  have v := Submodule.finrank_mono (squareSyzygy_three_zero (H:=H) h c)
  unfold squareSyzygyCorank
  omega

noncomputable def squareSyzygyRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) := squareSyzygyCorank G H - 693

local notation "c₂" => squareSyzygyRemainder G univ
local notation "c₃" => squareSyzygyRemainder G H

theorem squareSyzygy_remainder (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + e₁ = 49896 + c₂ := by
  have a := squareSyzygy_full h
  have b := squareSyzygy_three_corank h univ
  unfold squareSyzygyRemainder
  omega

theorem squareSyzygy_targets (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ m₀ ↔ e₁ ≤ 5444 + c₂) ∧ (m₀ ≤ 550 ↔ c₂ ≤ 4652 + e₁) := by
  have a := squareSyzygy_remainder h
  omega

theorem squareSyzygy_skew_target (h : G.IsSRGWith 99 14 1 2) {f : V → ℚ}
    (b : finrank ℚ (LinearMap.ker (squareSyzygySkew G f)) ≤ 593 + c₂) :
    450 ≤ m₀ := by
  apply (squareSyzygy_targets h).1.mpr
  have a := squareSyzygy_recovery h f
  omega

theorem squareSyzygy_below (h : G.IsSRGWith 99 14 1 2) (s : H.card = 95) :
    m₀ < 450 ↔ c₃ ≤ 1169 + e₀ := by
  have a := squareSyzygy_balance h H
  have b := squareSyzygy_three_corank h H
  rw [s] at a
  unfold squareSyzygyRemainder
  omega

end Conway99.Correspondence
