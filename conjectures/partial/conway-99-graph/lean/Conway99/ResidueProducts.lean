module

public import Conway99.ResiduePins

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

lemma residue_sym_overlap (h : G.IsSRGWith 99 14 1 2) {u v : V → 𝔽}
    (a : u ∈ U₇) (b : v ∈ H₇) : residueSym V (vecMulVec u v) ∈ P₇ := by
  rw [← residue_merged_eq h] at b
  obtain ⟨e,p,f,q,rfl⟩ := Submodule.mem_sup.mp b
  refine ⟨vecMulVec e u + vecMulVec u f,
    (residueRect E₇ F₇).add_mem (residue_rect_simple p a.2) (residue_rect_simple a.1 q),?_⟩
  ext i j
  simp only [residueSym,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,transpose_apply,
    vecMulVec_apply,Pi.add_apply]
  ring

lemma residue_sym_product (h : G.IsSRGWith 99 14 1 2)
    (b : ∀ i, (S₇ * W) i ∈ H₇) : residueSym V (S₇ * W) ∈ P₇ := by
  obtain ⟨L,hL⟩ := (LinearMap.id : (H₇) →ₗ[𝔽] (H₇)).exists_extend
  let f := (H₇).subtype.comp L
  have a (i : V) : f ((S₇ * W) i) = (S₇ * W) i :=
    congrArg Subtype.val (LinearMap.congr_fun hL ⟨_,b i⟩)
  have d : S₇ * W = ∑ j, vecMulVec ((S₇).col j) (f (W j)) := by
    ext i k
    have e : (S₇ * W) i = ∑ j, S₇ i j • W j := by
      funext l
      simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have t := a i
    rw [e,map_sum] at t
    simp only [map_smul] at t
    have c := congrFun t.symm k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at c
    simpa only [Matrix.sum_apply,vecMulVec_apply,Matrix.col_apply,Matrix.mul_apply] using c
  rw [d,map_sum]
  exact Submodule.sum_mem _ (fun j _ => residue_sym_overlap h (residue_seidel_column h j)
    (show f (W j) ∈ H₇ from (L (W j)).property))

lemma residue_zero_left (h : G.IsSRGWith 99 14 1 2) (a : X ∈ P₇) : S₇ * X = 0 := by
  ext i j
  have p := (residue_ker_lt h).le (residue_column_mem a j)
  exact congrFun (LinearMap.mem_ker.mp p) i

lemma residue_square_zero (h : G.IsSRGWith 99 14 1 2) : S₇ * S₇ = 0 := by
  ext i j
  have p := (residue_ker_lt h).le (residue_overlap_merged (residue_seidel_column h j))
  exact congrFun (LinearMap.mem_ker.mp p) i

lemma residue_product_rows (h : G.IsSRGWith 99 14 1 2)
    (c : residueLoad W = 0) (p : S₇ * W * S₇ = 0) (i : V) :
    (S₇ * W) i ∈ H₇ := by
  have d : (S₇ * W) i ∈ LinearMap.ker (S₇).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,← PrismRank.seidel_symm G,
      Matrix.mulVec_transpose,PrismRank.seidel_symm]
    funext j
    exact congrArg (fun M => M i j) p
  have a : ∑ j, (S₇ * W) i j = 0 := by
    change residueLoad (S₇ * W) i = 0
    rw [residue_load_mul,c,Matrix.mulVec_zero,Pi.zero_apply]
  have z := residue_center_ker h d
  rw [a,show (fun _ : V => (0 : 𝔽)) = 0 from rfl,sub_zero] at z
  exact z

lemma residue_turn_product (s : Wᵀ = -W) (c : residueLoad W = 0) :
    residueSym V (S₇ * W) = (2 : 𝔽) • residueChange G W := by
  change S₇ * W + (S₇ * W)ᵀ = _
  rw [transpose_mul,s,PrismRank.seidel_symm,Matrix.neg_mul]
  have t : S₇ * W = -(W * S₇)ᵀ := by
    rw [transpose_mul,s,PrismRank.seidel_symm,Matrix.mul_neg,neg_neg]
  have u : A₇ * W = -(W * A₇)ᵀ := by
    rw [transpose_mul,s,residue_adj_transpose,Matrix.mul_neg,neg_neg]
  ext i j
  rw [residueChange,t,u]
  simp only [Matrix.add_apply,Matrix.neg_apply,transpose_apply,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul,residue_load_seidel,c,Pi.zero_apply]
  have b : W j i = -W i j := congrArg (fun M => M i j) s
  rw [b]
  ring

theorem residue_turn_forms (h : G.IsSRGWith 99 14 1 2)
    (s : Wᵀ = -W) (c : residueLoad W = 0) :
    residueChange G W ∈ P₇ ↔ S₇ * W * S₇ = 0 := by
  have a := residue_turn_product (G := G) s c
  constructor
  · intro p
    have z := residue_zero_left h ((P₇).smul_mem (2 : 𝔽) p)
    rw [← a] at z
    change S₇ * (S₇ * W + (S₇ * W)ᵀ) = 0 at z
    rw [Matrix.mul_add,← Matrix.mul_assoc,residue_square_zero h,Matrix.zero_mul,zero_add,
      transpose_mul,s,PrismRank.seidel_symm,Matrix.neg_mul,Matrix.mul_neg,neg_eq_zero,
      ← Matrix.mul_assoc] at z
    exact z
  intro p
  have z := residue_sym_product h (residue_product_rows h c p)
  rw [a] at z
  exact ((P₇).smul_mem_iff (by decide : (2 : 𝔽) ≠ 0)).mp z

end Conway99.Correspondence
