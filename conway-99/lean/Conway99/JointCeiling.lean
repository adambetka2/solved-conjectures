module

public import Conway99.TipCeiling
public import Conway99.ThinMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem joint_cube_bound (h : G.IsSRGWith 99 14 1 2) :
    2005 * (Module.finrank ℚ (squareSpace G) : ℚ) + 14/375 * diagonalGap G <
      2005 * 716 - 36856 + cubeMass G := by
  have t := weighted_ceiling h (a := 19/125) (b := 7/250) (y := 2579/100000)
    (by norm_num) (by norm_num) (by norm_num)
  unfold mixedBound at t
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have r : (Module.finrank ℚ (squareSpace G) : ℚ) ≤ 716 := by exact_mod_cast tip_ceiling h
  linarith only [t,r,p,met_third h]

theorem joint_endpoint (h : G.IsSRGWith 99 14 1 2)
    (e : Module.finrank ℚ (squareSpace G) = 716) :
    (prismPairs G).card ≤ 451 ∧ 36856 < cubeMass G ∧
      diagonalGap G + 75 * ((prismPairs G).card : ℚ) < 47272 := by
  have r : (Module.finrank ℚ (squareSpace G) : ℚ) = 716 := by exact_mod_cast e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have d := diagonal_gap_nonneg G
  refine ⟨?_,?_,?_⟩
  · have t := weighted_ceiling h (a := 1477/10000) (b := 1293/50000) (y := 12941/500000)
      (by norm_num) (by norm_num) (by norm_num)
    unfold mixedBound at t
    by_contra! n
    have q : (452 : ℚ) ≤ (prismPairs G).card := by exact_mod_cast Nat.succ_le_of_lt n
    linarith only [q,t,r,d,met_third h,cube_budget h]
  · linarith only [r,d,joint_cube_bound h]
  · have t := weighted_ceiling h (a := 153/1000) (b := 127/4000) (y := 643/25000)
      (by norm_num) (by norm_num) (by norm_num)
    unfold mixedBound at t
    linarith only [t,r,p,met_third h,cube_budget h]

theorem joint_ceiling (h : G.IsSRGWith 99 14 1 2)
    (c : cubeMass G ≤ 36856 ∨ 452 ≤ (prismPairs G).card ∨
      47272 ≤ diagonalGap G + 75 * ((prismPairs G).card : ℚ)) :
    Module.finrank ℚ (squareSpace G) ≤ 715 := by
  by_contra! n
  obtain ⟨p,k,d⟩ := joint_endpoint h (le_antisymm (tip_ceiling h) n)
  rcases c with a|a|a
  · exact (not_le_of_gt k) a
  · omega
  · exact (not_le_of_gt d) a

theorem joint_cube_ceiling (h : G.IsSRGWith 99 14 1 2) :
    (cubeMass G ≤ 28800 → Module.finrank ℚ (squareSpace G) ≤ 711) ∧
    (cubeMass G ≤ 16000 → Module.finrank ℚ (squareSpace G) ≤ 705) := by
  have t := joint_cube_bound h
  have d := diagonal_gap_nonneg G
  constructor
  · intro a
    have r : (Module.finrank ℚ (squareSpace G) : ℚ) < 712 := by linarith
    have s : Module.finrank ℚ (squareSpace G) < 712 := by exact_mod_cast r
    omega
  · intro a
    have r : (Module.finrank ℚ (squareSpace G) : ℚ) < 706 := by linarith
    have s : Module.finrank ℚ (squareSpace G) < 706 := by exact_mod_cast r
    omega

theorem endpoint_trace (h : G.IsSRGWith 99 14 1 2)
    (e : Module.finrank ℚ (squareSpace G) = 716) :
    35620/9 ≤ LinearMap.trace ℚ (Matrix V V ℚ) (thinGap G) ∧
      returnMass G ≤ 10824 := by
  have p : ((prismPairs G).card : ℚ) ≤ 451 := by exact_mod_cast (joint_endpoint h e).1
  rw [thin_gap_trace h,return_mass_prisms h]
  constructor <;> linarith

end Conway99.Correspondence
