module

public import Conway99.ResidueSigns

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

variable {R W B : Matrix V V 𝔽} {z : V}

local notation "D₇" => residueArcs G

local notation "W₇" => residueWedge (residueOverlap G)
local notation "L₇" => LinearMap.mulRight 𝔽 (PrismRank.seidel G)

local notation "J₇" => residueRestrictions G

def residueSymmetricArcs (G : _root_.SimpleGraph V) :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | X ∈ residueArcs G ∧ X.IsSymm}
  zero_mem' := ⟨Submodule.zero_mem _,Matrix.isSymm_zero⟩
  add_mem' := fun {_X _Y} a b => ⟨Submodule.add_mem _ a.1 b.1,a.2.add b.2⟩
  smul_mem' := fun c _X a => ⟨Submodule.smul_mem _ c a.1,a.2.smul c⟩

def residueAdjustments (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  residueWedge (residueOverlap G) ⊔
    (residueSymmetricArcs G).map (LinearMap.mulRight 𝔽 (PrismRank.seidel G))

def residueConstraint (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (residueAdjustments G).mkQ.comp (LinearMap.mulRight 𝔽 (PrismRank.seidel G))

noncomputable def residueConstraintRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank 𝔽 ((residueSigns G).map (residueConstraint G))

lemma residue_adjustment_iff :
    X ∈ LinearMap.ker (residueConstraint G) ↔
      ∃ B ∈ residueSymmetricArcs G, (X - B) * S₇ ∈ W₇ := by
  rw [LinearMap.mem_ker,residueConstraint,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,residueAdjustments,Submodule.mem_sup]
  constructor
  · rintro ⟨Y,p,_,⟨B,q,rfl⟩,e⟩
    refine ⟨B,q,?_⟩
    change Y + B * S₇ = X * S₇ at e
    rw [Matrix.sub_mul,← e,add_sub_cancel_right]
    exact p
  rintro ⟨B,q,e⟩
  refine ⟨_,e,_,⟨B,q,rfl⟩,?_⟩
  change (X - B) * S₇ + B * S₇ = X * S₇
  rw [Matrix.sub_mul,sub_add_cancel]

theorem residue_adjustment_law (h : G.IsSRGWith 99 14 1 2) :
    X ∈ LinearMap.ker (residueConstraint G) ↔
      ∃ B ∈ residueSymmetricArcs G, ((X - B) * S₇)ᵀ = -((X - B) * S₇) := by
  rw [residue_adjustment_iff]
  exact ⟨fun ⟨B,q,e⟩ => ⟨B,q,e.1⟩,fun ⟨B,q,e⟩ => ⟨B,q,residue_product_wedge h e⟩⟩

lemma residue_extended_image (h : G.IsSRGWith 99 14 1 2) :
    (residueExtended G).map (residueTrim G) ≤
      residueSigns G ⊓ LinearMap.ker (residueConstraint G) := by
  rintro _ ⟨X,p,rfl⟩
  obtain ⟨s,_,t,_⟩ := residue_extended_law h p
  refine ⟨residue_trim_signs h p,(residue_adjustment_law h).mpr
    ⟨residueTrim G X - X,⟨residue_trim_close X,(residue_trim_symm s).sub s⟩,?_⟩⟩
  rw [sub_sub_cancel]
  exact t

lemma residue_extended_loss (h : G.IsSRGWith 99 14 1 2) :
    residueExtended G ⊓ LinearMap.ker (residueTrim G) ≤ residueSlides G := by
  rintro X ⟨p,q⟩
  obtain ⟨s,_,a,_⟩ := residue_extended_law h p
  have b : X ∈ D₇ := by
    have d := residue_trim_close (G := G) X
    rw [LinearMap.mem_ker.mp q,zero_sub,Submodule.neg_mem_iff] at d
    exact d
  have t := (residue_arc_split h b a).1
  rw [s.eq,← two_smul 𝔽,map_smul] at t
  exact ⟨b,s,(smul_eq_zero.mp t).resolve_left (by decide)⟩

theorem residue_constraint_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + residueConstraintRank G ≤
      1715 + finrank 𝔽 (residueSlides G) := by
  have a := Submodule.finrank_mono (residue_extended_image h)
  have b := Submodule.finrank_mono (residue_extended_loss h)
  have c := residue_restrict_rank (residueExtended G) (residueTrim G)
  have d := residue_restrict_rank (residueSigns G) (residueConstraint G)
  have e := residue_extended_exact h
  have f := residue_sign_dimension h
  unfold residueConstraintRank
  omega

theorem residue_constraint_target (h : G.IsSRGWith 99 14 1 2)
    (b : 1165 + finrank 𝔽 (residueSlides G) ≤ residueConstraintRank G) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have t := residue_constraint_bound h
  omega

theorem residue_constraint_cross (h : G.IsSRGWith 99 14 1 2)
    (b : 1266 + finrank 𝔽 (residueSlides G) ≤ residueConstraintRank G) :
    finrank ℚ (squareSpace G) < 450 := by
  have t := residue_constraint_bound h
  omega

end Conway99.Correspondence
