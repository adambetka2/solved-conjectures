module

public import Conway99.PrismDeletion

@[expose] public section
set_option autoImplicit false

namespace Conway99.PrismRank

open Finset Rigidity Diagonal Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def dotOrth {F : Type*} [Field F] {κ : Type*} [Fintype κ]
    (K : Submodule F (κ → F)) : Submodule F (κ → F) where
  carrier := {v | ∀ k ∈ K, dotProduct v k = 0}
  zero_mem' _ _ := by simp
  add_mem' {u v} hu hv k hk := by rw [add_dotProduct, hu k hk, hv k hk, add_zero]
  smul_mem' a {v} hv k hk := by rw [smul_dotProduct, hv k hk, smul_zero]

lemma mem_dotOrth {F : Type*} [Field F] {κ : Type*} [Fintype κ]
    {K : Submodule F (κ → F)} {v : κ → F} :
    v ∈ dotOrth K ↔ ∀ k ∈ K, dotProduct v k = 0 := Iff.rfl

def dotDualMap (F : Type*) [Field F] (κ : Type*) [Fintype κ] :
    (κ → F) →ₗ[F] Module.Dual F (κ → F) where
  toFun v :=
    { toFun := fun w => dotProduct v w
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun a x => by simp [dotProduct_smul] }
  map_add' u v := by ext w; exact add_dotProduct u v w
  map_smul' a v := by ext w; simp [smul_dotProduct]

lemma dotDualMap_injective (F : Type*) [Field F] (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Function.Injective (dotDualMap F κ) := by
  intro u v h
  funext i
  have hi := congrArg (fun f => f (Pi.single i (1 : F))) h
  simpa [dotDualMap, dotProduct_single] using hi

lemma dotDualMap_surjective (F : Type*) [Field F] (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Function.Surjective (dotDualMap F κ) := by
  have heq : Module.finrank F (κ → F) = Module.finrank F (Module.Dual F (κ → F)) :=
    (Subspace.dual_finrank_eq (K := F) (V := κ → F)).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp
    (dotDualMap_injective F κ)

theorem finrank_add_finrank_dotOrth {F : Type*} [Field F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Submodule F (κ → F)) :
    Module.finrank F K + Module.finrank F (dotOrth K) = Fintype.card κ := by
  let Φ : (κ → F) →ₗ[F] Module.Dual F K := K.subtype.dualMap.comp (dotDualMap F κ)
  have hker : LinearMap.ker Φ = dotOrth K := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Φ, mem_dotOrth]
    constructor
    · intro hv k hk
      have := congrArg (fun f => f ⟨k, hk⟩) hv
      simpa [dotDualMap] using this
    · intro hv
      ext ⟨k, hk⟩
      simpa [dotDualMap] using hv k hk
  have hsurj : Function.Surjective Φ :=
    (LinearMap.dualMap_surjective_of_injective K.injective_subtype).comp
      (dotDualMap_surjective F κ)
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := Φ.finrank_range_add_finrank_ker
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

theorem range_transpose_eq_dotOrth_ker {F : Type*} [Field F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F) :
    LinearMap.range Xᵀ.mulVecLin = dotOrth (LinearMap.ker X.mulVecLin) := by
  have hle : LinearMap.range Xᵀ.mulVecLin ≤ dotOrth (LinearMap.ker X.mulVecLin) := by
    rintro v ⟨y, rfl⟩ k hk
    rw [LinearMap.mem_ker, mulVecLin_apply] at hk
    rw [mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, hk, dotProduct_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hrn := X.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hrn
  have horth := finrank_add_finrank_dotOrth (LinearMap.ker X.mulVecLin)
  rw [finrank_range_mulVecLin, rank_transpose]
  omega

theorem rank_mul_transpose_add_deficit {F : Type*} [Field F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F) :
    (X * Xᵀ).rank + Module.finrank F (LinearMap.ker X.mulVecLin) +
      Module.finrank F ↥(LinearMap.ker X.mulVecLin ⊓ dotOrth (LinearMap.ker X.mulVecLin)) =
      Fintype.card κ := by
  let K := LinearMap.ker X.mulVecLin
  let T := X.mulVecLin.domRestrict (dotOrth K)
  have hrange : LinearMap.range T = LinearMap.range (X * Xᵀ).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, T, LinearMap.domRestrict_apply, mulVecLin_apply]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      rw [← range_transpose_eq_dotOrth_ker X] at hv
      obtain ⟨u, rfl⟩ := hv
      exact ⟨u, (mulVec_mulVec u X Xᵀ).symm⟩
    · rintro ⟨u, rfl⟩
      have hv : Xᵀ *ᵥ u ∈ dotOrth K := by
        rw [← range_transpose_eq_dotOrth_ker X]
        exact ⟨u, rfl⟩
      exact ⟨⟨Xᵀ *ᵥ u, hv⟩, mulVec_mulVec u X Xᵀ⟩
  let e : LinearMap.ker T ≃ₗ[F] ↥(K ⊓ dotOrth K) :=
    { toFun := fun v => ⟨v.val.val, v.property, v.val.property⟩
      invFun := fun v => ⟨⟨v.val, v.property.2⟩, v.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := T.finrank_range_add_finrank_ker
  rw [hrange, finrank_range_mulVecLin, e.finrank_eq] at hrn
  have horth := finrank_add_finrank_dotOrth K
  dsimp only [K] at hrn horth
  omega

theorem rank_mul_transpose_deficit {F : Type*} [Field F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F) :
    Fintype.card κ - (X * Xᵀ).rank =
      Module.finrank F (LinearMap.ker X.mulVecLin) +
      Module.finrank F ↥(LinearMap.ker X.mulVecLin ⊓ dotOrth (LinearMap.ker X.mulVecLin)) := by
  have := rank_mul_transpose_add_deficit X
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def cross (L : Lines G) : Matrix (Rest L) (Partners L) (ZMod 7) :=
  (gram G).submatrix Subtype.val Subtype.val

def partnerGram (L : Lines G) : Matrix (Partners L) (Partners L) (ZMod 7) :=
  (gram G).submatrix Subtype.val Subtype.val

def partnerCols (L : Lines G) : Matrix (Lines G) (Partners L) (ZMod 7) :=
  (gram G).submatrix id Subtype.val

def partnerIncidence (L : Lines G) : Matrix (Partners L) V (ZMod 7) :=
  (incidence G).submatrix Subtype.val id

def partnerKernel (L : Lines G) : Submodule (ZMod 7) (Partners L → ZMod 7) :=
  LinearMap.ker (cross L).mulVecLin

lemma gram_symm (G : SimpleGraph V) [DecidableRel G.Adj] : (gram G)ᵀ = gram G := by
  rw [gram, transpose_mul, transpose_mul, transpose_transpose, seidel_symm, Matrix.mul_assoc]

lemma residual_sq_eq_neg_cross_mul_transpose (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    residual L ^ 2 = -(cross L * (cross L)ᵀ) := by
  rw [pow_two, eq_neg_iff_add_eq_zero]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply, add_comm]
  have k := Fintype.sum_subtype_add_sum_subtype (fun M => gram G L M = 4)
    (fun M => gram G i.val M * gram G M j.val)
  have h1 : ∑ M : Partners L, cross L i M * (cross L)ᵀ M j =
      ∑ M : Partners L, gram G i.val M.val * gram G M.val j.val := by
    refine sum_congr rfl fun M _ => ?_
    simp only [cross, transpose_apply, submatrix_apply]
    have hs : gram G j.val M.val = gram G M.val j.val :=
      congrFun (congrFun (gram_symm G) M.val) j.val
    rw [hs]
  rw [h1]
  exact k.trans (by rw [← Matrix.mul_apply, gram_square h, Matrix.zero_apply])

lemma square_rank_eq_cross_mul_transpose (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    (residual L ^ 2).rank = (cross L * (cross L)ᵀ).rank := by
  rw [residual_sq_eq_neg_cross_mul_transpose h L, ← neg_one_smul (ZMod 7),
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by decide : (-1 : ZMod 7) ≠ 0))]

theorem square_rank_add_deficit (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    (residual L ^ 2).rank + Module.finrank (ZMod 7) (partnerKernel L) +
      Module.finrank (ZMod 7) ↥(partnerKernel L ⊓ dotOrth (partnerKernel L)) =
      Fintype.card (Partners L) := by
  rw [square_rank_eq_cross_mul_transpose h L]
  exact rank_mul_transpose_add_deficit (cross L)

theorem rank_deficit (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Fintype.card (Partners L) - (residual L ^ 2).rank =
      Module.finrank (ZMod 7) (partnerKernel L) +
      Module.finrank (ZMod 7) ↥(partnerKernel L ⊓ dotOrth (partnerKernel L)) := by
  have := square_rank_add_deficit h L
  omega

def extendPartner (L : Lines G) (c : Partners L → ZMod 7) : Lines G → ZMod 7 :=
  fun M => if h : gram G L M = 4 then c ⟨M, h⟩ else 0

lemma gram_mulVec_extendPartner (L : Lines G) (c : Partners L → ZMod 7) :
    gram G *ᵥ extendPartner L c = partnerCols L *ᵥ c := by
  funext M
  simp only [mulVec, dotProduct]
  have k := Fintype.sum_subtype_add_sum_subtype (fun N => gram G L N = 4)
    (fun N => gram G M N * extendPartner L c N)
  rw [← k]
  have hz : ∑ N : Rest L, gram G M N.val * extendPartner L c N.val = 0 := by
    refine sum_eq_zero fun N _ => ?_
    simp [extendPartner, N.property]
  rw [hz, add_zero]
  refine sum_congr rfl fun P _ => ?_
  simp [extendPartner, P.property, partnerCols]

theorem ker_cross_eq_ker_partnerCols (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    LinearMap.ker (cross L).mulVecLin = LinearMap.ker (partnerCols L).mulVecLin := by
  let Hrow : Matrix (Rest L) (Lines G) (ZMod 7) := (gram G).submatrix Subtype.val id
  have hlo : (residual L).rank ≤ Hrow.rank :=
    rank_submatrix_le Hrow id Subtype.val
  rw [residual_rank h L, ← rank_eq h] at hlo
  have hhi : Hrow.rank ≤ (gram G).rank :=
    rank_submatrix_le (gram G) Subtype.val id
  have hr : Hrow.rank = (gram G).rank := le_antisymm hhi hlo
  have hle : LinearMap.ker (gram G).mulVecLin ≤ LinearMap.ker Hrow.mulVecLin := by
    intro w hw
    rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
    funext M
    have hM := congrFun hw M.val
    simpa [Hrow, mulVec, dotProduct] using hM
  have hker : LinearMap.ker (gram G).mulVecLin = LinearMap.ker Hrow.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have p := (gram G).mulVecLin.finrank_range_add_finrank_ker
    have q := Hrow.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin] at p q
    omega
  ext c
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  have hc : Hrow *ᵥ extendPartner L c = cross L *ᵥ c := by
    funext M
    have hM := congrFun (gram_mulVec_extendPartner L c) M.val
    simpa [Hrow, cross, partnerCols, mulVec, dotProduct] using hM
  constructor
  · intro h0
    have h1 : extendPartner L c ∈ LinearMap.ker Hrow.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, hc, h0]
    rw [← hker, LinearMap.mem_ker, mulVecLin_apply, gram_mulVec_extendPartner] at h1
    exact h1
  · intro h0
    funext M
    have hM := congrFun h0 M.val
    simpa [cross, partnerCols, mulVec, dotProduct] using hM

theorem mem_partnerKernel_iff_block (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (c : Partners L → ZMod 7) :
    c ∈ partnerKernel L ↔ cross L *ᵥ c = 0 ∧ partnerGram L *ᵥ c = 0 := by
  rw [partnerKernel, ker_cross_eq_ker_partnerCols h L, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h0
    refine ⟨?_, ?_⟩
    · funext M
      simpa [cross, partnerCols, mulVec, dotProduct] using congrFun h0 M.val
    · funext P
      simpa [partnerGram, partnerCols, mulVec, dotProduct] using congrFun h0 P.val
  · rintro ⟨h1, h2⟩
    funext M
    by_cases hM : gram G L M = 4
    · simpa [partnerGram, partnerCols, mulVec, dotProduct] using congrFun h2 ⟨M, hM⟩
    · simpa [cross, partnerCols, mulVec, dotProduct] using congrFun h1 ⟨M, hM⟩

lemma partnerCols_eq_mul (L : Lines G) :
    partnerCols L = incidence G * seidel G * (partnerIncidence L)ᵀ := by
  ext M P
  change (incidence G * seidel G * (incidence G)ᵀ) M P.val =
    ∑ j, (incidence G * seidel G) M j * incidence G P.val j
  rw [Matrix.mul_apply]
  rfl

theorem mem_partnerKernel_iff_seidel (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (c : Partners L → ZMod 7) :
    c ∈ partnerKernel L ↔ seidel G *ᵥ ((partnerIncidence L)ᵀ *ᵥ c) = 0 := by
  rw [partnerKernel, ker_cross_eq_ker_partnerCols h L, LinearMap.mem_ker, mulVecLin_apply,
    partnerCols_eq_mul, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h0
    have h1 := congrArg ((incidence G)ᵀ *ᵥ ·) h0
    rw [mulVec_zero, mulVec_mulVec, mulVec_mulVec, scaled h, smul_mulVec] at h1
    funext v
    have hv := congrFun h1 v
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by decide)
  · intro h0
    rw [h0, mulVec_zero]

end Conway99.PrismRank
