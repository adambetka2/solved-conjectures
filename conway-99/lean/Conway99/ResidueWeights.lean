module

public import Conway99.ResidueSupport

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

def residueLoad (X : Matrix V V 𝔽) : V → 𝔽 := fun i => ∑ j, X i j

omit [DecidableEq V] in
lemma residue_load_mul (X Z : Matrix V V 𝔽) :
    residueLoad (X * Z) = X *ᵥ residueLoad Z := by
  funext i
  simp only [residueLoad,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_sum]
  rw [sum_comm]

lemma residue_load_seidel (X : Matrix V V 𝔽)
    (i j : V) : (X * S₇) i j = X i j + 2 * (X * A₇) i j - residueLoad X i := by
  have a : (S₇ *ᵥ X i) j = (X * S₇) i j :=
    congrFun ((congrArg (fun M => M *ᵥ X i) (PrismRank.seidel_symm G)).symm.trans
      (Matrix.mulVec_transpose _ _)) j
  have b : (A₇ *ᵥ X i) j = (X * A₇) i j :=
    congrFun ((congrArg (fun M => M *ᵥ X i) (residue_adj_transpose G)).symm.trans
      (Matrix.mulVec_transpose _ _)) j
  rw [← a,residue_seidel_apply,b]
  rfl

omit [DecidableEq V] in
lemma residue_read_product (X : Matrix V V 𝔽) (e f : V → 𝔽) :
    ∑ i, ∑ j, e i * f j * X i j = e ⬝ᵥ (X *ᵥ f) := by
  simp only [dotProduct,Matrix.mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma residue_compatible_pair (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇)
    {e f : V → 𝔽} (a : e ∈ E₇) (b : f ∈ F₇) : e ⬝ᵥ (Y₇ *ᵥ f) = 0 := by
  have s := (residue_equal h w).symm
  have p := residue_compatible_iff.mp m _
    (show residueSym V (vecMulVec e f) ∈ P₇ from ⟨_,residue_rect_simple a b,rfl⟩)
  have t : ∑ i, ∑ j, (e i * f j + e j * f i) * Y₇ i j = 0 := p
  simp only [add_mul,sum_add_distrib] at t
  have c : ∑ i, ∑ j, e j * f i * Y₇ i j = ∑ i, ∑ j, e i * f j * Y₇ i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (e i * f j * ·) (s.apply i j)
  rw [c,← two_mul,residue_read_product] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

lemma residue_seidel_column (h : G.IsSRGWith 99 14 1 2) (i : V) : (S₇).col i ∈ U₇ := by
  rw [residue_overlap_eq h]
  exact ⟨Pi.single i 1,Matrix.mulVec_single_one _ _⟩

lemma residue_sandwich (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇) : S₇ * Y₇ * S₇ = 0 := by
  rw [Matrix.mul_assoc]
  ext i j
  have t := residue_compatible_pair h m (residue_seidel_column h i).1
    (residue_seidel_column h j).2
  have s : (S₇).col i = S₇ i := congrArg (fun X => X i) (PrismRank.seidel_symm G)
  rw [s] at t
  exact t

lemma residue_load_equation (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇) (i : V) :
    6 * residueLoad Y₇ i - 4 * (A₇ *ᵥ residueLoad Y₇) i + ∑ j, residueLoad Y₇ j = 0 := by
  have p := residue_equal h w
  have a : (A₇ * Y₇) i i = 0 := by
    have e : (A₇ * Y₇) i i = (Y₇ * A₇) i i :=
      congrArg (fun M => M i i) (show (A₇ * Y₇)ᵀ = Y₇ * A₇ by
        rw [transpose_mul,p.symm.eq,residue_adj_transpose])
    exact e.trans (p.first_zero i)
  have e : (S₇ * Y₇) i i = (Y₇ * S₇) i i :=
    congrArg (fun M => M i i) (show (S₇ * Y₇)ᵀ = Y₇ * S₇ by
      rw [transpose_mul,p.symm.eq,PrismRank.seidel_symm])
  have b : (S₇ * Y₇ * A₇) i i = (A₇ * Y₇ * S₇) i i :=
    congrArg (fun M => M i i) (show (S₇ * Y₇ * A₇)ᵀ = A₇ * Y₇ * S₇ by
      rw [transpose_mul,transpose_mul,p.symm.eq,PrismRank.seidel_symm,residue_adj_transpose,
        Matrix.mul_assoc])
  have t := congrArg (fun M => M i i) (residue_sandwich h m)
  rw [residue_load_seidel,e,b,residue_load_seidel,residue_load_seidel,p.diag,p.first_zero,
    a,p.neighbor_pair h,residue_load_mul,residue_load_mul,residue_seidel_apply,Matrix.zero_apply] at t
  unfold residueLoad at t ⊢
  linear_combination t

omit [DecidableEq V] in
lemma residue_adj_uniform (h : G.IsSRGWith 99 14 1 2) (c : 𝔽) :
    A₇ *ᵥ (fun _ => c) = 0 := by
  funext i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular,nsmul_eq_mul,
    show ((14 : ℕ) : 𝔽) = 0 by decide,zero_mul]
  rfl

theorem residue_load_constant (h : G.IsSRGWith 99 14 1 2) (m : w ∈ C₇) (i : V) :
    residueLoad Y₇ i = ∑ j, residueLoad Y₇ j := by
  let z := residueLoad Y₇
  have a : (4 : 𝔽) • (A₇ *ᵥ z) = (6 : 𝔽) • z + (fun _ => ∑ j, z j) := by
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    exact (by linear_combination -residue_load_equation h m j :
      4 * (A₇ *ᵥ residueLoad Y₇) j = 6 * residueLoad Y₇ j + ∑ k, residueLoad Y₇ k)
  have f := congrArg (fun u => A₇ *ᵥ u) a
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,residue_adj_uniform h,add_zero] at f
  have b := congrFun a i
  have c := congrFun f i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,residue_adj_double h] at b c
  have d : 66 * z i + 11 * ∑ j, z j = 0 := by linear_combination 2 * c + 5 * b
  rw [show (66 : 𝔽) = 3 by decide,show (11 : 𝔽) = -3 by decide,neg_mul,← sub_eq_add_neg,
    ← mul_sub] at d
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (by decide))

end Conway99.Correspondence
