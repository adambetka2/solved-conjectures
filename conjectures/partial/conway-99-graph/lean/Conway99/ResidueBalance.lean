module

public import Conway99.ResidueLifts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

def residueCommuting (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule 𝔽 (↥(residueSites G) → 𝔽) :=
  residueCompatible G ⊓ LinearMap.ker (residueCommutator G)

noncomputable def residueMissing (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank 𝔽 (residueFar G) - finrank 𝔽 (residueObstruction G)

noncomputable def residueEdgeLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  595 - finrank 𝔽 ((residueWedge (residueOverlap G)).map (residueEdgeMap G))

noncomputable def residueLiftLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank 𝔽 (residueCommuting G) - finrank 𝔽 (residueValues G)

theorem residue_compatible_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 C₇ + 297 = (finrank 𝔽 U₇).choose 2 + finrank 𝔽 T₇ := by
  have a := Subspace.finrank_add_finrank_dualCoannihilator_eq ((P₇).map (residueRead G))
  rw [finrank_pi,Fintype.card_coe,residue_sites_card h] at a
  have b := residue_restrict_rank P₇ (residueRead G)
  have c := residue_form_exact E₇ F₇
  rw [(residue_dimensions h).1,(residue_dimensions h).2.1] at c
  unfold residueCompatible residueOverlap residueKernel
  omega

theorem residue_commuting_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueCommuting G) + residueEdgeLoss G =
      298 + finrank 𝔽 T₇ + residueMissing G := by
  have a := residue_compatible_exact h
  have b := residue_restrict_rank C₇ (residueCommutator G)
  have c := residue_restrict_rank (residueWedge U₇) (residueEdgeMap G)
  rw [residue_wedge_dimension] at c
  have d := residue_edge_bound h
  have e := Submodule.finrank_mono (residue_obstruction_le h)
  unfold residueCommuting residueEdgeLoss residueMissing residueFar residueObstruction
  unfold residueFar residueObstruction at e
  omega

theorem residue_balance (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + residueEdgeLoss G + residueLiftLoss G =
      231 + finrank 𝔽 T₇ + residueMissing G := by
  have a := residue_commuting_exact h
  have b := residue_values_exact h
  have c : residueValues G ≤ residueCommuting G :=
    le_inf (residue_values_compatible h) (residue_values_commute h)
  have d := Submodule.finrank_mono c
  unfold residueLiftLoss
  omega

theorem residue_upper (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + residueEdgeLoss G ≤
      231 + finrank 𝔽 T₇ + residueMissing G := by
  have a := residue_balance h
  omega

theorem residue_moderate (h : G.IsSRGWith 99 14 1 2)
    (b : finrank 𝔽 T₇ + residueMissing G ≤ 319 + residueEdgeLoss G) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := residue_upper h
  omega

theorem residue_below (h : G.IsSRGWith 99 14 1 2)
    (b : finrank 𝔽 T₇ + residueMissing G ≤ 218 + residueEdgeLoss G) :
    finrank ℚ (squareSpace G) < 450 := by
  have a := residue_upper h
  omega

theorem residue_lower_iff (h : G.IsSRGWith 99 14 1 2) :
    450 ≤ finrank ℚ (squareSpace G) ↔
      219 + residueEdgeLoss G + residueLiftLoss G ≤ finrank 𝔽 T₇ + residueMissing G := by
  have a := residue_balance h
  omega

theorem residue_upper_iff (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 550 ↔
      finrank 𝔽 T₇ + residueMissing G ≤ 319 + residueEdgeLoss G + residueLiftLoss G := by
  have a := residue_balance h
  omega

end Conway99.Correspondence
