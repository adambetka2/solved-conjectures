module

public import Conway99.ResidueFlows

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

variable {W : Matrix V V 𝔽}

local notation "D₇" => Dual 𝔽 (G.edgeSet → 𝔽)

local notation "K₇" => residueFlows G

noncomputable def residueMotion (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Dual 𝔽 (G.edgeSet → 𝔽) →ₗ[𝔽] Matrix V V 𝔽 where
  toFun f := residueChange G (residueFlowMatrix G f)
  map_add' f g := by
    rw [map_add,residueChange,residueChange,residueChange,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' a f := by
    rw [map_smul,residueChange,residueChange,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    rfl

noncomputable def residueMotions (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (residueFlows G).map (residueMotion G)

noncomputable def residueFixed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residueFlows G ⊓ LinearMap.ker (residueMotion G)

local notation "R₇" => residueMotions G

lemma residue_motions_le (h : G.IsSRGWith 99 14 1 2) : R₇ ≤ T₇ := by
  rintro _ ⟨f,m,rfl⟩
  exact residue_flow_solution h m

noncomputable def residueRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank 𝔽 ((residueKernel G) ⧸ (residueMotions G).comap (residueKernel G).subtype)

theorem residue_remainder_exact (h : G.IsSRGWith 99 14 1 2) :
    residueRemainder G + finrank 𝔽 R₇ = finrank 𝔽 T₇ := by
  have t := Submodule.finrank_quotient_add_finrank ((R₇).comap (T₇).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe (residue_motions_le h)).finrank_eq] at t
  exact t

theorem residue_motion_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 R₇ + finrank 𝔽 (residueFixed G) = residueEdgeLoss G := by
  rw [← residue_flows_dimension h]
  exact residue_restrict_rank K₇ (residueMotion G)

theorem residue_quotient_balance (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank 𝔽 (residueFixed G) + residueLiftLoss G =
      231 + residueRemainder G + residueMissing G := by
  have a := residue_balance h
  have b := residue_remainder_exact h
  have c := residue_motion_exact h
  omega

theorem residue_quotient_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 231 + residueRemainder G + residueMissing G := by
  have a := residue_quotient_balance h
  omega

theorem residue_quotient_upper (h : G.IsSRGWith 99 14 1 2)
    (b : residueRemainder G + residueMissing G ≤ 319) : finrank ℚ (squareSpace G) ≤ 550 := by
  have a := residue_quotient_bound h
  omega

theorem residue_quotient_cross (h : G.IsSRGWith 99 14 1 2)
    (b : residueRemainder G + residueMissing G ≤ 218) : finrank ℚ (squareSpace G) < 450 := by
  have a := residue_quotient_bound h
  omega

theorem residue_quotient_lower (h : G.IsSRGWith 99 14 1 2) :
    450 ≤ finrank ℚ (squareSpace G) ↔
      219 + finrank 𝔽 (residueFixed G) + residueLiftLoss G ≤
        residueRemainder G + residueMissing G := by
  have a := residue_quotient_balance h
  omega

end Conway99.Correspondence
