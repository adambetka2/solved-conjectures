module

public import Conway99.ResidueWeights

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

def residueCovector (V : Type*) [Fintype V] : (V → 𝔽) →ₗ[𝔽] Dual 𝔽 (V → 𝔽) where
  toFun := fun u =>
    { toFun := fun v => u ⬝ᵥ v
      map_add' := dotProduct_add u
      map_smul' := fun c v => dotProduct_smul c u v }
  map_add' := fun u v => by ext; exact add_dotProduct _ _ _
  map_smul' := fun c u => by ext; exact smul_dotProduct _ _ _

lemma residue_covector_ker : LinearMap.ker (residueCovector V) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro u e
  funext i
  have t : u ⬝ᵥ Pi.single i 1 = 0 := congrArg (fun f : Dual 𝔽 (V → 𝔽) => f (Pi.single i 1)) e
  rwa [dotProduct_single_one] at t

lemma residue_covector_eq (h : G.IsSRGWith 99 14 1 2) :
    (U₇).map (residueCovector V) = (LinearMap.ker (S₇).mulVecLin).dualAnnihilator := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨u,a,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v b
    obtain ⟨z,rfl⟩ := residue_overlap_le h a
    change S₇ *ᵥ z ⬝ᵥ v = 0
    rw [← PrismRank.seidel_symm G,Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,
      show S₇ *ᵥ v = 0 from b,dotProduct_zero]
  have r := residue_restrict_rank U₇ (residueCovector V)
  rw [residue_covector_ker,inf_bot_eq,finrank_bot,add_zero,(residue_dimensions h).2.2.1] at r
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (S₇).mulVecLin)
  have b := LinearMap.finrank_range_add_finrank_ker (S₇).mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at b
  omega

lemma residue_center_ker (h : G.IsSRGWith 99 14 1 2) {v : V → 𝔽}
    (b : v ∈ LinearMap.ker (S₇).mulVecLin) : v - (fun _ => ∑ i, v i) ∈ H₇ := by
  rw [residue_merged_mem,Matrix.mulVec_sub,residue_adj_uniform h,sub_zero]
  funext i
  have t := congrFun (show S₇ *ᵥ v = 0 from b) i
  rw [residue_seidel_apply,Pi.zero_apply] at t
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have e : (7 : 𝔽) = 0 := by decide
  linear_combination 4 * t - ((A₇ *ᵥ v) i + v i - ∑ j, v j) * e

lemma residue_pair_merged (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇)
    {z v : V → 𝔽} (a : z ∈ U₇) (b : v ∈ H₇) : v ⬝ᵥ (Y₇ *ᵥ z) = 0 := by
  rw [← residue_merged_eq h] at b
  obtain ⟨e,p,f,q,rfl⟩ := Submodule.mem_sup.mp b
  rw [add_dotProduct,residue_compatible_pair h m p a.2,zero_add,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,(residue_equal h w).symm.eq,dotProduct_comm]
  exact residue_compatible_pair h m a.1 q

theorem residue_preserves_overlap (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇)
    {z : V → 𝔽} (a : z ∈ U₇) : Y₇ *ᵥ z ∈ U₇ := by
  have c : ∑ i, (Y₇ *ᵥ z) i = 0 := by
    have d : ∑ i, z i = 0 := residue_centered h (residue_plus_three a.1)
    simp only [Matrix.mulVec,dotProduct]
    rw [sum_comm]
    have s (j : V) : ∑ i, Y₇ i j = ∑ k, residueLoad Y₇ k := by
      rw [← residue_load_constant h m j]
      exact sum_congr rfl fun i _ => (residue_equal h w).symm.apply j i
    simp only [← sum_mul,s,← mul_sum,d,mul_zero]
  have e : residueCovector V (Y₇ *ᵥ z) ∈ (U₇).map (residueCovector V) := by
    rw [residue_covector_eq h,Submodule.mem_dualAnnihilator]
    intro v b
    have t := residue_pair_merged h m a (residue_center_ker h b)
    rw [sub_dotProduct] at t
    have u : (fun _ : V => ∑ i, v i) ⬝ᵥ (Y₇ *ᵥ z) = 0 := by rw [dotProduct,← mul_sum,c,mul_zero]
    rw [u,sub_zero,dotProduct_comm] at t
    exact t
  obtain ⟨y,d,f⟩ := e
  exact (LinearMap.ker_eq_bot.mp residue_covector_ker f) ▸ d

lemma residue_commutator_seidel (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇) :
    S₇ * Y₇ - Y₇ * S₇ = (2 : 𝔽) • residueCommutator G w := by
  have s := (residue_equal h w).symm.eq
  ext i j
  have a : (S₇ * Y₇) i j = (Y₇ * S₇) j i :=
    congrArg (fun M => M j i) (show (S₇ * Y₇)ᵀ = Y₇ * S₇ by
      rw [transpose_mul,s,PrismRank.seidel_symm])
  have b : (A₇ * Y₇) i j = (Y₇ * A₇) j i :=
    congrArg (fun M => M j i) (show (A₇ * Y₇)ᵀ = Y₇ * A₇ by
      rw [transpose_mul,s,residue_adj_transpose])
  change (S₇ * Y₇) i j - (Y₇ * S₇) i j = 2 * ((A₇ * Y₇) i j - (Y₇ * A₇) i j)
  rw [a,b,residue_load_seidel,residue_load_seidel,residue_load_constant h m j,
    residue_load_constant h m i,(residue_equal h w).symm.apply i j]
  ring

theorem residue_obstruction_image (h : G.IsSRGWith 99 14 1 2) (p : X ∈ B₇) (j : V) :
    X.col j ∈ U₇ := by
  obtain ⟨z,m,rfl⟩ := p
  have a : (S₇ * residueMatrix G z).col j ∈ U₇ := by
    rw [residue_overlap_eq h]
    exact ⟨(residueMatrix G z).col j,rfl⟩
  have b : (residueMatrix G z * S₇).col j ∈ U₇ :=
    residue_preserves_overlap h m (residue_seidel_column h j)
  have c : (S₇ * residueMatrix G z - residueMatrix G z * S₇).col j ∈ U₇ :=
    (U₇).sub_mem a b
  rw [residue_commutator_seidel h m] at c
  change (2 : 𝔽) • (residueCommutator G z).col j ∈ U₇ at c
  exact ((U₇).smul_mem_iff (by decide : (2 : 𝔽) ≠ 0)).mp c

end Conway99.Correspondence
