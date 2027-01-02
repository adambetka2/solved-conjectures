module

public import Conway99.ResidueShears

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

def residueRestrictions (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (residueArcs G).map (LinearMap.mulRight 𝔽 (PrismRank.seidel G))

local notation "J₇" => residueRestrictions G

lemma residue_arc_null (h : G.IsSRGWith 99 14 1 2) (p : R ∈ D₇) (t : R * S₇ = 0) : R = 0 := by
  ext i j
  change R i j = 0
  by_cases a : G.Adj i j
  · obtain ⟨z,b,e⟩ := residue_interpolate h i (fun k => if k.1 = j then 1 else 0)
    rw [residue_overlap_eq h] at b
    obtain ⟨u,c⟩ := b
    have d : R *ᵥ z = 0 := by
      rw [← c,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,t,Matrix.zero_mulVec]
    have w : (R *ᵥ z) i = ∑ k, R i k * (if k = j then 1 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      change R i k * z k = _
      by_cases n : G.Adj i k
      · rw [e ⟨k,n⟩]
      rw [residue_arc_zero p n,zero_mul,zero_mul]
    rw [d,Pi.zero_apply] at w
    simpa only [mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true] using w.symm
  exact residue_arc_zero p a

lemma residue_arc_injective (h : G.IsSRGWith 99 14 1 2) :
    Function.Injective ((L₇).domRestrict (residueShears G)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro R t
  exact Subtype.ext (residue_arc_null h R.2.1 t)

lemma residue_shear_image :
    (residueShears G).map L₇ = W₇ ⊓ J₇ := by
  apply le_antisymm
  · rintro _ ⟨R,p,rfl⟩
    exact ⟨p.2,⟨R,p.1,rfl⟩⟩
  rintro _ ⟨a,R,b,rfl⟩
  exact ⟨R,⟨b,a⟩,rfl⟩

theorem residue_restriction_loss (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ↥(W₇ ⊓ J₇) =
      finrank 𝔽 (residueSlides G) + finrank 𝔽 (residueStills G) := by
  rw [← residue_shear_image,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (residue_arc_injective h),residue_shear_dimension h]

theorem residue_restriction_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 ((W₇).map (J₇).mkQ) + finrank 𝔽 (residueSlides G) +
      finrank 𝔽 (residueStills G) = (finrank 𝔽 U₇).choose 2 := by
  have t := residue_restrict_rank W₇ (J₇).mkQ
  rw [Submodule.ker_mkQ,residue_restriction_loss h,residue_wedge_dimension] at t
  omega

end Conway99.Correspondence
