module

public import Conway99.SquareSyzygyRootModes

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "U" => modeImage G
local notation "N" => negativeImage G
local notation "D" => signs G
local notation "π₀" => signProjection G
local notation "𝓧" => squareSyzygyFields h univ

noncomputable def squareSyzygyRootBlind (h : G.IsSRGWith 99 14 1 2) :=
  LinearMap.ker (squareSyzygyRootTest h) ⊓ LinearMap.ker (squareSyzygyRootSum h univ)

theorem squareSyzygy_root_blind (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyRootNullity h ≤ 98 + finrank ℚ (squareSyzygyRootBlind h) := by
  have t := @restrict_rank ↥(squareSyzygyFields h univ) (V → ℚ) _ _ _ _ _
    (LinearMap.ker (squareSyzygyRootTest h)) (squareSyzygyRootSum h univ)
  have a : (LinearMap.ker (squareSyzygyRootTest h)).map (squareSyzygyRootSum h univ) ≤
      LinearMap.range (squareSyzygyRootSum h univ) := by
    rintro _ ⟨Y,_,rfl⟩
    exact ⟨Y,rfl⟩
  have r := (Submodule.finrank_mono a).trans (squareSyzygy_roots_rank h univ)
  unfold squareSyzygyRootBlind squareSyzygyRootNullity
  omega

theorem squareSyzygy_blind_target (h : G.IsSRGWith 99 14 1 2)
    (q : finrank ℚ (negativeTests G) + finrank ℚ (squareSyzygyRootBlind h) ≤
      18 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have t := squareSyzygy_root_blind h
  apply squareSyzygy_root_target h
  omega

def SquareSyzygyRootRecovery (h : G.IsSRGWith 99 14 1 2) :=
  ∀ Y : ↥(squareSyzygyFields h univ), squareSyzygyRootSum h univ Y = 0 →
    Opposed G (squareSyzygyRootTable h Y) ∧
    squareSyzygyRootTable h Y * G.adjMatrix ℚ = (3:ℚ) • squareSyzygyRootTable h Y ∧
    (squareSyzygyRootTable h Y = 0 → Y = 0)

theorem squareSyzygy_root_recovery (s : SquareSyzygyRootRecovery h) :
    squareSyzygyRootBlind h = ⊥ := by
  apply eq_bot_iff.mpr
  rintro Y ⟨m,n⟩
  have a := (squareSyzygy_root_test Y).mp m
  obtain ⟨u,v,z⟩ := s Y (LinearMap.mem_ker.mp n)
  exact z (squareSyzygy_pure_root h u v a)

theorem squareSyzygy_recovery_target (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyRootRecovery h)
    (q : finrank ℚ (negativeTests G) ≤ 18 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (M) ≤ 550 := by
  apply squareSyzygy_blind_target h
  rw [squareSyzygy_root_recovery s,finrank_bot,add_zero]
  exact q

end Conway99.Correspondence
