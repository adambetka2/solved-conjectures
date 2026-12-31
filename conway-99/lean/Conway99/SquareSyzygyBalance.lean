module

public import Conway99.SquareSyzygyTriples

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

noncomputable def squareSyzygyNullity (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) := finrank ℚ (LinearMap.ker (squareSyzygyMap G H (modeImage G)))

noncomputable def squareSyzygyCorank (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  finrank ℚ ((↥(squareSyzygyTriples G) → ℚ) ⧸
    LinearMap.range (squareSyzygyMap G H (modeImage G)))

local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

theorem squareSyzygy_dimension (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (P : Submodule ℚ (Matrix V V ℚ)) :
    finrank ℚ (LinearMap.range (squareSyzygyMap G H P)) +
    finrank ℚ (LinearMap.ker (squareSyzygyMap G H P)) = H.card * finrank ℚ P := by
  rw [LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi_fintype,
    sum_const,card_univ,Fintype.card_coe,smul_eq_mul]

theorem squareSyzygy_signed (h : G.IsSRGWith 99 14 1 2) :
    49203 ≤ finrank ℚ (LinearMap.ker (squareSyzygyMap G univ (Q))) := by
  have a := squareSyzygy_dimension G univ (Q)
  have b := Submodule.finrank_le (LinearMap.range (squareSyzygyMap G univ (Q)))
  rw [Module.finrank_pi,Fintype.card_coe,squareSyzygy_count h] at b
  rw [card_univ,h.card,signs_dimension h] at a
  omega

theorem squareSyzygy_balance (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    H.card * m₀ + squareSyzygyNullity G H + 156618 =
      2079 * H.card + squareSyzygyCorank G H := by
  have a := squareSyzygy_dimension G H (U)
  have b := (LinearMap.range (squareSyzygyMap G H (U))).finrank_quotient_add_finrank
  have c := congrArg (fun r : ℕ => H.card * r) (mode_image_rank h)
  simp only [Nat.mul_add] at c
  rw [Module.finrank_pi,Fintype.card_coe,squareSyzygy_count h] at b
  unfold squareSyzygyNullity squareSyzygyCorank
  omega

theorem squareSyzygy_full (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + e₁ = 49203 + c₁ := by
  have a := squareSyzygy_balance h univ
  rw [card_univ,h.card] at a
  omega

theorem squareSyzygy_lower (h : G.IsSRGWith 99 14 1 2) (b : e₁ ≤ 4751 + c₁) :
    450 ≤ m₀ := by
  have a := squareSyzygy_full h
  omega

theorem squareSyzygy_upper (h : G.IsSRGWith 99 14 1 2) (b : c₁ ≤ 5345 + e₁) :
    m₀ ≤ 550 := by
  have a := squareSyzygy_full h
  omega

theorem squareSyzygy_remove_four (h : G.IsSRGWith 99 14 1 2) (s : H.card = 95)
    (b : c₀ ≤ 1862 + e₀) : m₀ < 450 := by
  have a := squareSyzygy_balance h H
  rw [s] at a
  omega

theorem squareSyzygy_conflict (h : G.IsSRGWith 99 14 1 2) (s : H.card = 95)
    (b : e₁ ≤ 4751 + c₁) (c : c₀ ≤ 1862 + e₀) : False :=
  (Nat.not_lt.mpr (squareSyzygy_lower h b)) (squareSyzygy_remove_four h s c)

end Conway99.Correspondence
