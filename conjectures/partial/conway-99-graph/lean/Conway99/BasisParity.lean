module

public import Conway99.BinaryImage
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

structure BinaryFrame (G : _root_.SimpleGraph V) [DecidableRel G.Adj] where
  B : Matrix V (Fin 54) (ZMod 2)
  X : Matrix (Fin 54) V (ZMod 2)
  mul_BX : B * X = G.adjMatrix (ZMod 2)
  mul_XB : X * B = 1

lemma exists_binaryFrame (h : G.IsSRGWith 99 14 1 2) : Nonempty (BinaryFrame G) := by
  obtain ⟨B, X, _, _, hNX, hXB, _⟩ := exists_liftThree_factorization h
  refine ⟨⟨B.map binaryCast, X.map binaryCast, ?_, ?_⟩⟩
  · rw [← Matrix.map_mul, ← hNX, liftThree_map_binaryCast]
  · have h1 := congrArg (Matrix.map · binaryCast) hXB
    rw [Matrix.map_mul, cast_scale, Matrix.map_one binaryCast (map_zero _) (map_one _)] at h1
    have h77 : binaryCast 77 = (1 : ZMod 2) := by decide
    rw [h77, one_smul] at h1
    exact h1

namespace BinaryFrame

def omega (F : BinaryFrame G) : Matrix (Fin 54) (Fin 54) (ZMod 2) := F.Bᵀ * F.B

def psi (F : BinaryFrame G) : Matrix (Fin 54) (Fin 54) (ZMod 2) := F.X * F.Xᵀ

def coord (F : BinaryFrame G) (c : Corners G) (L : Face G) : Matrix (Fin 54) (Fin 2) (ZMod 2) :=
  F.X * c.binaryBlock L

omit [DecidableEq V] in
lemma mul_AB (F : BinaryFrame G) : G.adjMatrix (ZMod 2) * F.B = F.B := by
  rw [← F.mul_BX, Matrix.mul_assoc, F.mul_XB, Matrix.mul_one]

omit [DecidableEq V] in
lemma mul_XA (F : BinaryFrame G) : F.X * G.adjMatrix (ZMod 2) = F.X := by
  rw [← F.mul_BX, ← Matrix.mul_assoc, F.mul_XB, Matrix.one_mul]

omit [DecidableEq V] in
lemma omega_mul_psi (F : BinaryFrame G) : F.omega * F.psi = 1 := by
  calc F.omega * F.psi
      = F.Bᵀ * (F.B * F.X) * F.Xᵀ := by simp only [omega, psi, Matrix.mul_assoc]
    _ = F.Bᵀ * (G.adjMatrix (ZMod 2))ᵀ * F.Xᵀ := by
        rw [F.mul_BX, _root_.SimpleGraph.transpose_adjMatrix]
    _ = F.Bᵀ * (F.X * G.adjMatrix (ZMod 2))ᵀ := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (F.X * F.B)ᵀ := by rw [F.mul_XA, ← Matrix.transpose_mul]
    _ = 1 := by rw [F.mul_XB, Matrix.transpose_one]

omit [DecidableEq V] in
lemma det_omega (F : BinaryFrame G) : F.omega.det = 1 := by
  have h1 : F.omega.det * F.psi.det = 1 := by
    rw [← Matrix.det_mul, F.omega_mul_psi, Matrix.det_one]
  rcases zmod2_eq_zero_or_one F.omega.det with h0 | h1'
  · simp [h0] at h1
  · exact h1'

omit [DecidableEq V] in
lemma det_psi (F : BinaryFrame G) : F.psi.det = 1 := by
  have h1 : F.omega.det * F.psi.det = 1 := by
    rw [← Matrix.det_mul, F.omega_mul_psi, Matrix.det_one]
  rw [F.det_omega, one_mul] at h1
  exact h1

lemma mul_B_coord (F : BinaryFrame G) (c : Corners G) (L : Face G) :
    F.B * F.coord c L = G.adjMatrix (ZMod 2) * c.binaryBlock L := by
  rw [coord, ← Matrix.mul_assoc, F.mul_BX]

lemma sum_coord_form (F : BinaryFrame G) (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    ∑ L : Face G, F.coord c L * binaryJ * (F.coord c L)ᵀ = F.psi := by
  have hterm : ∀ L : Face G,
      F.coord c L * binaryJ * (F.coord c L)ᵀ =
        F.X * (c.binaryBlock L * binaryJ * (c.binaryBlock L)ᵀ) * F.Xᵀ := by
    intro L
    rw [coord, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, c.sum_binaryBlock_form h, F.mul_XA, psi]

lemma coord_omega_coord (F : BinaryFrame G) (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (L M : Face G) :
    (F.coord c L)ᵀ * F.omega * F.coord c M =
      (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M := by
  calc (F.coord c L)ᵀ * F.omega * F.coord c M
      = (F.B * F.coord c L)ᵀ * (F.B * F.coord c M) := by
        rw [omega, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (G.adjMatrix (ZMod 2) * c.binaryBlock L)ᵀ *
          (G.adjMatrix (ZMod 2) * c.binaryBlock M) := by
        rw [F.mul_B_coord, F.mul_B_coord]
    _ = (c.binaryBlock L)ᵀ * (G.adjMatrix (ZMod 2) * G.adjMatrix (ZMod 2)) *
          c.binaryBlock M := by
        rw [Matrix.transpose_mul, _root_.SimpleGraph.transpose_adjMatrix]
        simp only [Matrix.mul_assoc]
    _ = (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M := by
        rw [binaryAdj_sq h]

lemma coord_omega_coord_self (F : BinaryFrame G) (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (L : Face G) :
    (F.coord c L)ᵀ * F.omega * F.coord c L = binaryJ := by
  rw [F.coord_omega_coord h c L L, c.binaryBlock_interaction_self L]

omit [DecidableEq V] in
lemma mulVecLin_B_injective (F : BinaryFrame G) : Function.Injective F.B.mulVecLin := by
  intro y₁ y₂ hy
  have h1 := congrArg (fun v => F.X *ᵥ v) hy
  change F.X *ᵥ (F.B *ᵥ y₁) = F.X *ᵥ (F.B *ᵥ y₂) at h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, F.mul_XB, Matrix.one_mulVec,
    Matrix.one_mulVec] at h1
  exact h1

lemma blockMinor_eq_one_iff (F : BinaryFrame G) (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {U : Finset (Face G)} (hU : U.card = 27) :
    binaryColMinor (blockMatrix (F.coord c)) (U ×ˢ (Finset.univ : Finset (Fin 2))) = 1 ↔
      IsBinaryTriangleBasis c U := by
  have hcardU : Fintype.card (↥U × Fin 2) = 54 := by
    rw [Fintype.card_prod, Fintype.card_coe, hU, Fintype.card_fin]
  let e : Fin 54 ≃ ↥U × Fin 2 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardU])
  let I : Finset (Face G × Fin 2) := U ×ˢ (Finset.univ : Finset (Fin 2))
  let eI : Fin 54 ≃ ↥I :=
    { toFun := fun r => ⟨((e r).1.1, (e r).2), Finset.mem_product.mpr ⟨(e r).1.2, Finset.mem_univ _⟩⟩
      invFun := fun q => e.symm (⟨q.1.1, (Finset.mem_product.mp q.2).1⟩, q.1.2)
      left_inv := fun r => by
        apply e.injective
        simp
      right_inv := fun q => by
        apply Subtype.ext
        simp }
  let M : Matrix (Fin 54) (Fin 54) (ZMod 2) :=
    (blockMatrix (F.coord c)).submatrix id (fun r => (eI r : Face G × Fin 2))
  have hminor : binaryColMinor (blockMatrix (F.coord c)) I = M.det :=
    binaryColMinor_eq (blockMatrix (F.coord c)) I eI
  have hdet_iff : M.det = 1 ↔ LinearIndependent (ZMod 2) M.col := by
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rcases zmod2_eq_zero_or_one M.det with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcol : ∀ r : Fin 54, F.B.mulVecLin (M.col r) = c.projectedCols U (e r) := by
    intro r
    ext v
    change (F.B *ᵥ M.col r) v = (G.adjMatrix (ZMod 2) * c.binaryBlock (e r).1.1) v (e r).2
    rw [← F.mul_B_coord c (e r).1.1]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col, Matrix.transpose_apply, M,
      Matrix.submatrix_apply, id_eq, blockMatrix, Matrix.of_apply, eI]
    rfl
  have hli_iff : LinearIndependent (ZMod 2) M.col ↔ LinearIndependent (ZMod 2) (c.projectedCols U) := by
    have h1 : LinearIndependent (ZMod 2) M.col ↔
        LinearIndependent (ZMod 2) (fun r => F.B.mulVecLin (M.col r)) := by
      constructor
      · intro hli
        exact hli.map' F.B.mulVecLin (LinearMap.ker_eq_bot.mpr F.mulVecLin_B_injective)
      · intro hli
        exact LinearIndependent.of_comp F.B.mulVecLin hli
    have hcomp : (fun r => F.B.mulVecLin (M.col r)) = c.projectedCols U ∘ e := funext hcol
    rw [h1, hcomp]
    exact linearIndependent_equiv e
  rw [hminor, hdet_iff, hli_iff]
  constructor
  · intro hli
    refine ⟨hU, hli, ?_⟩
    have hle : Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) ≤ binaryImage G := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨(c.binaryBlock p.1.1).col p.2, by
        ext v
        simp [Corners.projectedCols, Matrix.mulVec, Matrix.col, Matrix.mul_apply, dotProduct]⟩
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, hcardU, finrank_binaryImage h]
  · intro hbasis
    exact hbasis.2.1

lemma card_bases_subset_zmod2 (F : BinaryFrame G) (h : G.IsSRGWith 99 14 1 2)
    (c : Corners G) (S : Finset (Face G)) :
    (((binaryTriangleBases c).filter fun U => U ⊆ S).card : ZMod 2) =
      (∑ L ∈ S, F.coord c L * binaryJ * (F.coord c L)ᵀ).det := by
  rw [det_sum_binary_blocks (by simp : Fintype.card (Fin 54) = 2 * 27) S (F.coord c)]
  have hterm : ∀ U ∈ S.powersetCard 27,
      binaryColMinor (blockMatrix (F.coord c)) (U ×ˢ (Finset.univ : Finset (Fin 2))) =
        if U ∈ (binaryTriangleBases c).filter fun U => U ⊆ S then (1 : ZMod 2) else 0 := by
    intro U hU
    obtain ⟨hUS, hUcard⟩ := Finset.mem_powersetCard.mp hU
    have hiff := F.blockMinor_eq_one_iff h c hUcard
    by_cases hB : IsBinaryTriangleBasis c U
    · have hmem : U ∈ (binaryTriangleBases c).filter fun U => U ⊆ S :=
        Finset.mem_filter.mpr ⟨(mem_binaryTriangleBases c).mpr hB, hUS⟩
      simp only [hmem, ↓reduceIte]
      exact hiff.mpr hB
    · have hnot : U ∉ (binaryTriangleBases c).filter fun U => U ⊆ S := by simp [hB]
      simp only [hnot, ↓reduceIte]
      rcases zmod2_eq_zero_or_one
          (binaryColMinor (blockMatrix (F.coord c)) (U ×ˢ (Finset.univ : Finset (Fin 2))))
        with h0 | h1
      · exact h0
      · exact (hB (hiff.mp h1)).elim
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hset : (S.powersetCard 27).filter (fun U => U ∈ (binaryTriangleBases c).filter fun U => U ⊆ S) =
      (binaryTriangleBases c).filter fun U => U ⊆ S := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_binaryTriangleBases]
    constructor
    · rintro ⟨_, hB, hUS⟩
      exact ⟨hB, hUS⟩
    · rintro ⟨hB, hUS⟩
      exact ⟨⟨hUS, hB.1⟩, hB, hUS⟩
  rw [hset]

end BinaryFrame

theorem odd_card_binaryTriangleBases (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Odd (binaryTriangleBases c).card := by
  obtain ⟨F⟩ := exists_binaryFrame h
  rw [← ZMod.natCast_eq_one_iff_odd]
  have hsub : (binaryTriangleBases c).filter (fun U => U ⊆ Finset.univ) = binaryTriangleBases c := by
    ext U
    simp only [Finset.mem_filter, Finset.subset_univ, and_true]
  have h1 := F.card_bases_subset_zmod2 h c Finset.univ
  rw [hsub, F.sum_coord_form h c, F.det_psi] at h1
  exact h1

lemma card_avoiding_triangle_mod_two (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (L : Face G) :
    (((binaryTriangleBases c).filter fun U => L ∉ U).card : ZMod 2) = 0 := by
  obtain ⟨F⟩ := exists_binaryFrame h
  have hfilter : (binaryTriangleBases c).filter (fun U => L ∉ U) =
      (binaryTriangleBases c).filter (fun U => U ⊆ Finset.univ.erase L) := by
    ext U
    simp [Finset.subset_iff]
  rw [hfilter, F.card_bases_subset_zmod2 h c (Finset.univ.erase L)]
  have hsum : ∑ T ∈ Finset.univ.erase L, F.coord c T * binaryJ * (F.coord c T)ᵀ =
      F.psi + F.coord c L * binaryJ * (F.coord c L)ᵀ := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun T : Face G => F.coord c T * binaryJ * (F.coord c T)ᵀ) (Finset.mem_univ L)
    rw [F.sum_coord_form h c] at hsplit
    ext i j
    have hij := congrArg (fun Z : Matrix (Fin 54) (Fin 54) (ZMod 2) => Z i j) hsplit
    simp only [Matrix.add_apply] at hij ⊢
    rw [← hij]
    have hc := zmod2_add_self ((F.coord c L * binaryJ * (F.coord c L)ᵀ) i j)
    linear_combination -hc
  rw [hsum]
  have hmul : (F.psi + F.coord c L * binaryJ * (F.coord c L)ᵀ).det =
      (F.omega * (F.psi + F.coord c L * binaryJ * (F.coord c L)ᵀ)).det := by
    rw [Matrix.det_mul, F.det_omega, one_mul]
  rw [hmul, Matrix.mul_add, F.omega_mul_psi]
  have hassoc : F.omega * (F.coord c L * binaryJ * (F.coord c L)ᵀ) =
      (F.omega * F.coord c L) * (binaryJ * (F.coord c L)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.det_one_add_mul_comm]
  have hinner : binaryJ * (F.coord c L)ᵀ * (F.omega * F.coord c L) = 1 := by
    calc binaryJ * (F.coord c L)ᵀ * (F.omega * F.coord c L)
        = binaryJ * ((F.coord c L)ᵀ * F.omega * F.coord c L) := by simp only [Matrix.mul_assoc]
      _ = binaryJ * binaryJ := by rw [F.coord_omega_coord_self h c L]
      _ = 1 := binaryJ_sq
  rw [hinner]
  have hzero : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + 1 = 0 := by
    ext i j
    exact zmod2_add_self _
  rw [hzero, Matrix.det_zero]

theorem odd_card_singleTriangleBases (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (L : Face G) :
    Odd (singleTriangleBases c L).card := by
  rw [← ZMod.natCast_eq_one_iff_odd]
  have hpart : (singleTriangleBases c L).card +
      ((binaryTriangleBases c).filter fun U => L ∉ U).card = (binaryTriangleBases c).card :=
    Finset.card_filter_add_card_filter_not (s := binaryTriangleBases c) (fun U => L ∈ U)
  have hmod := congrArg (Nat.cast (R := ZMod 2)) hpart
  push_cast at hmod
  rw [card_avoiding_triangle_mod_two h c L, add_zero,
    ZMod.natCast_eq_one_iff_odd.mpr (odd_card_binaryTriangleBases h c)] at hmod
  exact hmod

lemma card_avoiding_pair_mod_two (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    (((binaryTriangleBases c).filter fun U => L ∉ U ∧ M ∉ U).card : ZMod 2) =
      ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det := by
  obtain ⟨F⟩ := exists_binaryFrame h
  have hfilter : (binaryTriangleBases c).filter (fun U => L ∉ U ∧ M ∉ U) =
      (binaryTriangleBases c).filter (fun U => U ⊆ (Finset.univ.erase L).erase M) := by
    ext U
    simp only [Finset.mem_filter, Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hU, hL, hM⟩
      refine ⟨hU, fun T hTU => ?_⟩
      exact ⟨fun hTM => hM (hTM ▸ hTU), fun hTL => hL (hTL ▸ hTU)⟩
    · rintro ⟨hU, hsub⟩
      exact ⟨hU, fun hL => (hsub hL).2 rfl, fun hM => (hsub hM).1 rfl⟩
  rw [hfilter, F.card_bases_subset_zmod2 h c ((Finset.univ.erase L).erase M)]
  have hMmem : M ∈ Finset.univ.erase L := Finset.mem_erase.mpr ⟨hLM.symm, Finset.mem_univ M⟩
  have hsum : ∑ T ∈ (Finset.univ.erase L).erase M, F.coord c T * binaryJ * (F.coord c T)ᵀ =
      F.psi + (F.coord c L * binaryJ * (F.coord c L)ᵀ + F.coord c M * binaryJ * (F.coord c M)ᵀ) := by
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun T : Face G => F.coord c T * binaryJ * (F.coord c T)ᵀ) (Finset.mem_univ L)
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase L)
      (fun T : Face G => F.coord c T * binaryJ * (F.coord c T)ᵀ) hMmem
    rw [F.sum_coord_form h c, ← hsplit2] at hsplit1
    ext i j
    have hij := congrArg (fun Z : Matrix (Fin 54) (Fin 54) (ZMod 2) => Z i j) hsplit1
    simp only [Matrix.add_apply] at hij ⊢
    rw [← hij]
    have hL := zmod2_add_self ((F.coord c L * binaryJ * (F.coord c L)ᵀ) i j)
    have hM := zmod2_add_self ((F.coord c M * binaryJ * (F.coord c M)ᵀ) i j)
    linear_combination -hL - hM
  rw [hsum]
  let U₂ : Matrix (Fin 54) (Fin 2 ⊕ Fin 2) (ZMod 2) :=
    Matrix.of fun i => Sum.elim (F.coord c L i) (F.coord c M i)
  let V₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 54) (ZMod 2) :=
    Matrix.of fun a j =>
      Sum.elim (fun k => (binaryJ * (F.coord c L)ᵀ) k j)
        (fun k => (binaryJ * (F.coord c M)ᵀ) k j) a
  have hUV : U₂ * V₂ =
      F.coord c L * binaryJ * (F.coord c L)ᵀ + F.coord c M * binaryJ * (F.coord c M)ᵀ := by
    ext i j
    rw [Matrix.mul_assoc (F.coord c L), Matrix.mul_assoc (F.coord c M)]
    simp only [U₂, V₂, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
  rw [← hUV]
  have hmul : (F.psi + U₂ * V₂).det = (F.omega * (F.psi + U₂ * V₂)).det := by
    rw [Matrix.det_mul, F.det_omega, one_mul]
  rw [hmul, Matrix.mul_add, F.omega_mul_psi, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
  let K : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M
  have hKt : (c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L = Kᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      _root_.SimpleGraph.transpose_adjMatrix, Matrix.mul_assoc]
  have hVU : V₂ * (F.omega * U₂) =
      Matrix.fromBlocks
        (binaryJ * (F.coord c L)ᵀ * (F.omega * F.coord c L))
        (binaryJ * (F.coord c L)ᵀ * (F.omega * F.coord c M))
        (binaryJ * (F.coord c M)ᵀ * (F.omega * F.coord c L))
        (binaryJ * (F.coord c M)ᵀ * (F.omega * F.coord c M)) := by
    ext (a | a) (b | b) <;>
      simp only [U₂, V₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr]
  have hLL : binaryJ * (F.coord c L)ᵀ * (F.omega * F.coord c L) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.coord c L)ᵀ, F.coord_omega_coord_self h c L,
      binaryJ_sq]
  have hMM : binaryJ * (F.coord c M)ᵀ * (F.omega * F.coord c M) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.coord c M)ᵀ, F.coord_omega_coord_self h c M,
      binaryJ_sq]
  have hLM' : binaryJ * (F.coord c L)ᵀ * (F.omega * F.coord c M) = binaryJ * K := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.coord c L)ᵀ, F.coord_omega_coord h c L M]
  have hML' : binaryJ * (F.coord c M)ᵀ * (F.omega * F.coord c L) = binaryJ * Kᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.coord c M)ᵀ, F.coord_omega_coord h c M L, hKt]
  have hblock : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) + V₂ * (F.omega * U₂) =
      Matrix.fromBlocks 0 (binaryJ * K) (binaryJ * Kᵀ) 0 := by
    have hone : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) =
        Matrix.fromBlocks 1 0 0 1 := by
      ext (a | a) (b | b) <;> simp [Matrix.one_apply]
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + 1 = 0 := by
      ext i j; exact zmod2_add_self _
    rw [hVU, hLL, hMM, hLM', hML', hone, Matrix.fromBlocks_add, hdiag, zero_add, zero_add]
  rw [hblock, det_fromBlocks_offDiag_zmod2, Matrix.det_mul, Matrix.det_mul, binaryJ_det,
    Matrix.det_transpose, one_mul, zmod2_mul_self]

theorem card_pairTriangleBases_mod_two (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    ((pairTriangleBases c L M).card : ZMod 2) =
      1 + ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det := by
  let S := binaryTriangleBases c
  let A11 := S.filter fun U => L ∈ U ∧ M ∈ U
  let A10 := S.filter fun U => L ∈ U ∧ M ∉ U
  let A01 := S.filter fun U => L ∉ U ∧ M ∈ U
  let A00 := S.filter fun U => L ∉ U ∧ M ∉ U
  have hL : (S.filter fun U => L ∈ U).card = A11.card + A10.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S.filter fun U => L ∈ U)
      (fun U => M ∈ U)]
    simp only [A11, A10, Finset.filter_filter]
  have hnotL : (S.filter fun U => L ∉ U).card = A01.card + A00.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S.filter fun U => L ∉ U)
      (fun U => M ∈ U)]
    simp only [A01, A00, Finset.filter_filter]
  have hnotM : (S.filter fun U => M ∉ U).card = A10.card + A00.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S.filter fun U => M ∉ U)
      (fun U => L ∈ U)]
    congr 1 <;> (congr 1; ext U; simp only [A10, A00, Finset.mem_filter]; tauto)
  have hall : S.card = (S.filter fun U => L ∈ U).card + (S.filter fun U => L ∉ U).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun U => L ∈ U)).symm
  have hnat : A11.card + (S.filter fun U => L ∉ U).card + (S.filter fun U => M ∉ U).card =
      S.card + A00.card := by
    omega
  have hmod := congrArg (Nat.cast (R := ZMod 2)) hnat
  push_cast at hmod
  rw [card_avoiding_triangle_mod_two h c L, card_avoiding_triangle_mod_two h c M, add_zero,
    add_zero, ZMod.natCast_eq_one_iff_odd.mpr (odd_card_binaryTriangleBases h c),
    card_avoiding_pair_mod_two h c hLM] at hmod
  exact hmod

theorem odd_card_pairTriangleBases_iff (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    Odd (pairTriangleBases c L M).card ↔
      ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det = 0 := by
  rw [← ZMod.natCast_eq_one_iff_odd, card_pairTriangleBases_mod_two h c hLM]
  rcases zmod2_eq_zero_or_one
      ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det with h0 | h1
  · simp [h0]
  · simp [h1, zmod2_add_self]

theorem even_card_pairTriangleBases_iff (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    Even (pairTriangleBases c L M).card ↔
      ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det = 1 := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_pairTriangleBases_mod_two h c hLM]
  rcases zmod2_eq_zero_or_one
      ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det with h0 | h1
  · simp [h0]
  · simp [h1, zmod2_add_self]

def binaryTriangleGram (c : Corners G) (U : Finset (Face G)) :
    Matrix (↥U × Fin 2) (↥U × Fin 2) (ZMod 2) :=
  Matrix.of fun p q =>
    ((c.binaryBlock p.1.1)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock q.1.1) p.2 q.2

theorem isBinaryTriangleBasis_iff_gram_det (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {U : Finset (Face G)} (hU : U.card = 27) :
    IsBinaryTriangleBasis c U ↔ (binaryTriangleGram c U).det = 1 := by
  obtain ⟨F⟩ := exists_binaryFrame h
  rw [← F.blockMinor_eq_one_iff h c hU]
  have hcardU : Fintype.card (↥U × Fin 2) = 54 := by
    rw [Fintype.card_prod, Fintype.card_coe, hU, Fintype.card_fin]
  let e : Fin 54 ≃ ↥U × Fin 2 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardU])
  let I : Finset (Face G × Fin 2) := U ×ˢ (Finset.univ : Finset (Fin 2))
  let eI : Fin 54 ≃ ↥I :=
    { toFun := fun r => ⟨((e r).1.1, (e r).2), Finset.mem_product.mpr ⟨(e r).1.2, Finset.mem_univ _⟩⟩
      invFun := fun q => e.symm (⟨q.1.1, (Finset.mem_product.mp q.2).1⟩, q.1.2)
      left_inv := fun r => by apply e.injective; simp
      right_inv := fun q => by apply Subtype.ext; simp }
  let M : Matrix (Fin 54) (Fin 54) (ZMod 2) :=
    (blockMatrix (F.coord c)).submatrix id (fun r => (eI r : Face G × Fin 2))
  have hminor : binaryColMinor (blockMatrix (F.coord c)) I = M.det :=
    binaryColMinor_eq (blockMatrix (F.coord c)) I eI
  have hgram : (binaryTriangleGram c U).submatrix e e = Mᵀ * F.omega * M := by
    ext r s
    have h1 := congrArg (fun Z : Matrix (Fin 2) (Fin 2) (ZMod 2) => Z (e r).2 (e s).2)
      (F.coord_omega_coord h c (e r).1.1 (e s).1.1)
    simpa [binaryTriangleGram, M, blockMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, eI] using h1.symm
  have hdetG : (binaryTriangleGram c U).det = M.det := by
    rw [← Matrix.det_submatrix_equiv_self e (binaryTriangleGram c U), hgram, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, F.det_omega, mul_one, zmod2_mul_self]
  rw [hminor, hdetG]

lemma binaryBlock_span_eq (c₁ c₂ : Corners G) (L : Face G) :
    Submodule.span (ZMod 2) (Set.range (c₁.binaryBlock L).col) =
      Submodule.span (ZMod 2) (Set.range (c₂.binaryBlock L).col) := by
  have hdiff : ∀ (c : Corners G) (a b : V), a ∈ L.val → b ∈ L.val →
      (fun i => (if i = a then (1 : ZMod 2) else 0) + (if i = b then 1 else 0)) ∈
        Submodule.span (ZMod 2) (Set.range (c.binaryBlock L).col) := by
    intro c a b ha hb
    rw [c.points L] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hcol0 : (c.binaryBlock L).col 0 =
        fun i => (if i = c.x L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0) := rfl
    have hcol1 : (c.binaryBlock L).col 1 =
        fun i => (if i = c.y L then (1 : ZMod 2) else 0) + (if i = c.z L then 1 else 0) := rfl
    have h0 : (c.binaryBlock L).col 0 ∈ Submodule.span (ZMod 2) (Set.range (c.binaryBlock L).col) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : (c.binaryBlock L).col 1 ∈ Submodule.span (ZMod 2) (Set.range (c.binaryBlock L).col) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h01 : (c.binaryBlock L).col 0 + (c.binaryBlock L).col 1 ∈
        Submodule.span (ZMod 2) (Set.range (c.binaryBlock L).col) := Submodule.add_mem _ h0 h1
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · convert Submodule.zero_mem _ using 1; ext i; exact zmod2_add_self _
    · convert h01 using 1
      ext i
      rw [Pi.add_apply, hcol0, hcol1]
      have hz := zmod2_add_self (if i = c.z L then (1 : ZMod 2) else 0)
      linear_combination -hz
    · rwa [← hcol0]
    · convert h01 using 1
      ext i
      rw [Pi.add_apply, hcol0, hcol1]
      have hz := zmod2_add_self (if i = c.z L then (1 : ZMod 2) else 0)
      linear_combination -hz
    · convert Submodule.zero_mem _ using 1; ext i; exact zmod2_add_self _
    · rwa [← hcol1]
    · convert h0 using 1
      ext i
      rw [hcol0, add_comm]
    · convert h1 using 1
      ext i
      rw [hcol1, add_comm]
    · convert Submodule.zero_mem _ using 1; ext i; exact zmod2_add_self _
  have hle : ∀ (c a : Corners G),
      Submodule.span (ZMod 2) (Set.range (c.binaryBlock L).col) ≤
        Submodule.span (ZMod 2) (Set.range (a.binaryBlock L).col) := by
    intro c a
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hx : c.x L ∈ L.val := by rw [c.points L]; simp
    have hy : c.y L ∈ L.val := by rw [c.points L]; simp
    have hz : c.z L ∈ L.val := by rw [c.points L]; simp
    fin_cases j
    · exact hdiff a (c.x L) (c.z L) hx hz
    · exact hdiff a (c.y L) (c.z L) hy hz
  exact le_antisymm (hle c₁ c₂) (hle c₂ c₁)

theorem isBinaryTriangleBasis_congr_corners (h : G.IsSRGWith 99 14 1 2)
    (c₁ c₂ : Corners G) (U : Finset (Face G)) :
    IsBinaryTriangleBasis c₁ U ↔ IsBinaryTriangleBasis c₂ U := by
  have hspan_eq : Submodule.span (ZMod 2) (Set.range (c₁.projectedCols U)) =
      Submodule.span (ZMod 2) (Set.range (c₂.projectedCols U)) := by
    have hrewrite : ∀ c : Corners G,
        Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) =
          ⨆ L : ↥U, Submodule.map (G.adjMatrix (ZMod 2)).mulVecLin
            (Submodule.span (ZMod 2) (Set.range (c.binaryBlock L.1).col)) := by
      intro c
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨L, j⟩, rfl⟩
        refine Submodule.mem_iSup_of_mem L ?_
        refine ⟨(c.binaryBlock L.1).col j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
        ext v
        simp [Corners.projectedCols, Matrix.mulVec, Matrix.col, Matrix.mul_apply, dotProduct]
      · refine iSup_le fun L => ?_
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change (G.adjMatrix (ZMod 2)).mulVecLin ((c.binaryBlock L.1).col j) ∈
          Submodule.span (ZMod 2) (Set.range (c.projectedCols U))
        refine Submodule.subset_span ⟨(L, j), ?_⟩
        ext v
        simp [Corners.projectedCols, Matrix.mulVec, Matrix.col, Matrix.mul_apply, dotProduct]
    rw [hrewrite c₁, hrewrite c₂]
    refine iSup_congr fun L => ?_
    rw [binaryBlock_span_eq c₁ c₂ L.1]
  have hiff : ∀ c : Corners G, IsBinaryTriangleBasis c U ↔
      U.card = 27 ∧ Submodule.span (ZMod 2) (Set.range (c.projectedCols U)) = binaryImage G := by
    intro c
    constructor
    · rintro ⟨hc, _, hs⟩; exact ⟨hc, hs⟩
    · rintro ⟨hc, hs⟩
      refine ⟨hc, ?_, hs⟩
      have hcardU : Fintype.card (↥U × Fin 2) = 54 := by
        rw [Fintype.card_prod, Fintype.card_coe, hc, Fintype.card_fin]
      exact linearIndependent_iff_card_eq_finrank_span.mpr (by
        rw [Set.finrank, hs, finrank_binaryImage h, hcardU])
  rw [hiff c₁, hiff c₂, hspan_eq]

theorem binaryTriangleBases_congr_corners (h : G.IsSRGWith 99 14 1 2) (c₁ c₂ : Corners G) :
    binaryTriangleBases c₁ = binaryTriangleBases c₂ := by
  ext U
  simp [isBinaryTriangleBasis_congr_corners h c₁ c₂ U]

end Conway99.Transport
