module

public import Conway99.ResidueGradients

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

def residueCompatible (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  ((residueForms (residuePlus G) (residueMinus G)).map (residueRead G)).dualCoannihilator

def residueMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(residueSites G) → 𝔽) →ₗ[𝔽] Matrix V V 𝔽 where
  toFun := fun w => Matrix.of fun i j => residueSpread G w (i,j)
  map_add' := fun w z => by ext; simp
  map_smul' := fun a w => by ext; simp

def residueCommutator (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(residueSites G) → 𝔽) →ₗ[𝔽] Matrix V V 𝔽 where
  toFun := fun w => residueChange G (residueMatrix G w)
  map_add' := fun w z => by
    rw [map_add,residueChange,residueChange,residueChange,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' := fun a w => by
    rw [map_smul,residueChange,residueChange,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    rfl

def residueObstruction (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (residueCompatible G).map (residueCommutator G)

variable {w : ↥(residueSites G) → 𝔽}

lemma residue_compatible_iff :
    w ∈ residueCompatible G ↔ ∀ X ∈ P₇, residueRead G X w = 0 := by
  rw [residueCompatible,Submodule.mem_dualCoannihilator]
  refine ⟨fun a Y p => a _ ⟨Y,p,rfl⟩,?_⟩
  rintro a _ ⟨Y,p,rfl⟩
  exact a Y p

lemma residue_values_compatible (h : G.IsSRGWith 99 14 1 2) :
    residueValues G ≤ residueCompatible G := by
  intro w q
  rw [residue_compatible_iff]
  rintro _ ⟨Y,p,rfl⟩
  change residueRead G (Y + Yᵀ) w = 0
  rw [map_add,LinearMap.add_apply,residue_read_symm h Y q,residue_read_zero h p q,add_zero]

lemma residue_values_commute (h : G.IsSRGWith 99 14 1 2) :
    residueValues G ≤ LinearMap.ker (residueCommutator G) := by
  intro w a
  obtain ⟨Y,z,q,b,c⟩ := residue_dual_lift (Submodule.mem_comap.mp a)
  have f := ((dual_iff h).mp q).2.2.2.2
  rw [LinearMap.mem_ker]
  change A₇ * residueMatrix G w - residueMatrix G w * A₇ = 0
  rw [sub_eq_zero]
  ext i j
  have t := congrArg (fun M => M i j) f
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply] at t ⊢
  simp only [b] at t
  have d : ∑ k ∈ G.neighborFinset i, z (k,j) = ∑ k ∈ G.neighborFinset j, z (i,k) := by
    exact_mod_cast t
  have e := congrArg (Int.cast : ℤ → 𝔽) d
  simp only [Int.cast_sum,c] at e
  exact e

theorem residue_compatible_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueCompatible G) + 297 ≤
      (finrank 𝔽 U₇).choose 2 + finrank 𝔽 T₇ := by
  have a := Subspace.finrank_add_finrank_dualCoannihilator_eq ((P₇).map (residueRead G))
  rw [finrank_pi,Fintype.card_coe,residue_sites_card h] at a
  have b := residue_restrict_rank P₇ (residueRead G)
  have c := residue_forms_dimension E₇ F₇
  have d := Nat.mul_le_mul (residue_mode_lower h).1 (residue_mode_lower h).2
  unfold residueCompatible residueOverlap residueKernel
  omega

theorem residue_commutator_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + 364 + finrank 𝔽 (residueObstruction G) ≤
      (finrank 𝔽 U₇).choose 2 + finrank 𝔽 T₇ := by
  have a := residue_compatible_dimension h
  have b := residue_restrict_rank (residueCompatible G) (residueCommutator G)
  have c := Submodule.finrank_mono (le_inf (residue_values_compatible h) (residue_values_commute h))
  have d := residue_values_lower h
  unfold residueObstruction
  omega

theorem residue_transfer (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank 𝔽 (residueObstruction G) ≤ 497 + finrank 𝔽 T₇ := by
  have a := residue_commutator_bound h
  have b := Nat.choose_le_choose 2 (residue_overlap_bound h)
  rw [Nat.choose_two_right 42] at b
  omega

theorem residue_threshold (h : G.IsSRGWith 99 14 1 2)
    (a : finrank 𝔽 T₇ ≤ finrank 𝔽 (residueObstruction G) + 53) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have t := residue_transfer h
  omega

theorem residue_strict (h : G.IsSRGWith 99 14 1 2)
    (a : finrank 𝔽 T₇ + 48 ≤ finrank 𝔽 (residueObstruction G)) :
    finrank ℚ (squareSpace G) < 450 := by
  have t := residue_transfer h
  omega

end Conway99.Correspondence
