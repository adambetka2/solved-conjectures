module

public import Conway99.PairInteraction
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def rationalThreeEigenspace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℚ (V → ℚ) :=
  Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin 3

def rationalProjection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (77 : ℚ)⁻¹ • (liftThree G).map (Int.castRingHom ℚ)

def Corners.rationalProjectedCols (c : Corners G) (U : Finset (Face G)) :
    ↥U × Fin 2 → V → ℚ :=
  fun p => (rationalProjection G * (c.directions p.1.1).map (Int.castRingHom ℚ)).col p.2

def IsRationalTriangleBasis (c : Corners G) (U : Finset (Face G)) : Prop :=
  U.card = 27 ∧
    LinearIndependent ℚ (c.rationalProjectedCols U) ∧
    Submodule.span ℚ (Set.range (c.rationalProjectedCols U)) = rationalThreeEigenspace G

def integralTriangleGram (c : Corners G) (U : Finset (Face G)) :
    Matrix (↥U × Fin 2) (↥U × Fin 2) ℤ :=
  Matrix.of fun p q => ((c.directions p.1.1)ᵀ * liftThree G * c.directions q.1.1) p.2 q.2

def rationalTriangleGram (c : Corners G) (U : Finset (Face G)) :
    Matrix (↥U × Fin 2) (↥U × Fin 2) ℚ :=
  Matrix.of fun p q => dotProduct (c.rationalProjectedCols U p) (c.rationalProjectedCols U q)

omit [Fintype V] [DecidableEq V] in
lemma rationalAdj_eq_map (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℚ = (Matrix.of (edge G)).map (Int.castRingHom ℚ) := by
  ext i j
  by_cases h : G.Adj i j <;> simp [edge, h]

omit [Fintype V] in
lemma rationalProjection_transpose (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (rationalProjection G)ᵀ = rationalProjection G := by
  rw [rationalProjection, Matrix.transpose_smul, ← Matrix.transpose_map, lift_transpose]

lemma rationalProjection_sq (h : G.IsSRGWith 99 14 1 2) :
    rationalProjection G * rationalProjection G = rationalProjection G := by
  rw [rationalProjection, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, lift_square h,
    cast_scale, smul_smul, smul_smul]
  norm_num

lemma rationalAdj_mul_rationalProjection (h : G.IsSRGWith 99 14 1 2) :
    G.adjMatrix ℚ * rationalProjection G = (3 : ℚ) • rationalProjection G := by
  have h1 : Matrix.of (edge G) * liftThree G = (3 : ℤ) • liftThree G := by
    have e := lift_center h
    rw [center, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at e
    exact (sub_eq_zero.mp e).symm
  have h2 := congrArg (Matrix.map · (Int.castRingHom ℚ)) h1
  rw [Matrix.map_mul, cast_scale, ← rationalAdj_eq_map] at h2
  rw [rationalProjection, Matrix.mul_smul, h2, smul_comm]
  simp

lemma range_rationalProjection_eq_eigenspace (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (rationalProjection G).mulVecLin = rationalThreeEigenspace G := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [rationalThreeEigenspace, Module.End.mem_eigenspace_iff]
    change G.adjMatrix ℚ *ᵥ (rationalProjection G *ᵥ v) = (3 : ℚ) • (rationalProjection G *ᵥ v)
    rw [Matrix.mulVec_mulVec, rationalAdj_mul_rationalProjection h, Matrix.smul_mulVec]
  · intro v hv
    rw [rationalThreeEigenspace, Module.End.mem_eigenspace_iff] at hv
    have hv' : G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v := hv
    have hsumA : ∑ i : V, (G.adjMatrix ℚ *ᵥ v) i = (14 : ℚ) * ∑ j : V, v j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hdeg := degree h j
      have hcast : ∑ i : V, G.adjMatrix ℚ i j = ∑ i : V, (edge G j i : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : G.Adj i j
        · simp [edge, hij, hij.symm]
        · have hji : ¬ G.Adj j i := fun h' => hij h'.symm
          simp [edge, hij, hji]
      rw [hcast, ← Int.cast_sum, hdeg]
      norm_num
    have hsum3 : ∑ i : V, (G.adjMatrix ℚ *ᵥ v) i = (3 : ℚ) * ∑ j : V, v j := by
      rw [hv']
      simp [Finset.mul_sum]
    have hsum0 : ∑ j : V, v j = 0 := by linarith
    have hJ : ((constantMatrix V).map (Int.castRingHom ℚ)) *ᵥ v = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, constantMatrix] using hsum0
    have hlift : (liftThree G).map (Int.castRingHom ℚ) *ᵥ v = (77 : ℚ) • v := by
      have hmap : (liftThree G).map (Int.castRingHom ℚ) =
          (11 : ℚ) • G.adjMatrix ℚ + (44 : ℚ) • (1 : Matrix V V ℚ) -
            (2 : ℚ) • (constantMatrix V).map (Int.castRingHom ℚ) := by
        ext i j
        simp only [liftThree, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, constantMatrix, rationalAdj_eq_map]
        by_cases hij : i = j <;> simp [hij]
      rw [hmap, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hv', hJ, smul_zero, sub_zero, smul_smul, ← add_smul]
      norm_num
    refine ⟨v, ?_⟩
    change rationalProjection G *ᵥ v = v
    rw [rationalProjection, Matrix.smul_mulVec, hlift, smul_smul]
    norm_num

theorem finrank_rationalThreeEigenspace (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (rationalThreeEigenspace G) = 54 := by
  obtain ⟨B, X, _, _, hNX, hXB, _⟩ := exists_liftThree_factorization h
  let Bq : Matrix V (Fin 54) ℚ := B.map (Int.castRingHom ℚ)
  let Xq : Matrix (Fin 54) V ℚ := (77 : ℚ)⁻¹ • X.map (Int.castRingHom ℚ)
  have hBXq : Bq * Xq = rationalProjection G := by
    rw [rationalProjection, hNX, Matrix.map_mul, Matrix.mul_smul]
  have hXBq : Xq * Bq = 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom ℚ)) hXB
    rw [Matrix.map_mul, cast_scale] at h1
    rw [Matrix.smul_mul, h1, smul_smul]
    norm_num
  have hrange : rationalThreeEigenspace G = LinearMap.range Bq.mulVecLin := by
    rw [← range_rationalProjection_eq_eigenspace h]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨Xq *ᵥ v, ?_⟩
      change Bq *ᵥ (Xq *ᵥ v) = rationalProjection G *ᵥ v
      rw [Matrix.mulVec_mulVec, hBXq]
    · rintro _ ⟨y, rfl⟩
      refine ⟨Bq *ᵥ y, ?_⟩
      change rationalProjection G *ᵥ (Bq *ᵥ y) = Bq *ᵥ y
      rw [Matrix.mulVec_mulVec, ← hBXq, Matrix.mul_assoc, hXBq, Matrix.mul_one]
  have hinj : Function.Injective Bq.mulVecLin := by
    intro y₁ y₂ hy
    have h1 := congrArg (fun v => Xq *ᵥ v) hy
    change Xq *ᵥ (Bq *ᵥ y₁) = Xq *ᵥ (Bq *ᵥ y₂) at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXBq, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
    exact h1
  rw [hrange]
  have heq := LinearEquiv.ofInjective Bq.mulVecLin hinj
  rw [← heq.finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma integralTriangleGram_map_binaryCast (c : Corners G) (U : Finset (Face G)) :
    (integralTriangleGram c U).map binaryCast = binaryTriangleGram c U := by
  ext p q
  simp only [integralTriangleGram, binaryTriangleGram, Matrix.map_apply, Matrix.of_apply]
  have h1 : (((c.directions p.1.1)ᵀ * liftThree G * c.directions q.1.1).map binaryCast) p.2 q.2 =
      ((c.binaryBlock p.1.1)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock q.1.1) p.2 q.2 := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, liftThree_map_binaryCast,
      ← c.binaryBlock_eq_map, ← c.binaryBlock_eq_map]
  simpa [Matrix.map_apply] using h1

theorem isBinaryTriangleBasis_iff_odd_integralGram_det (h : G.IsSRGWith 99 14 1 2)
    (c : Corners G) {U : Finset (Face G)} (hU : U.card = 27) :
    IsBinaryTriangleBasis c U ↔ Odd (integralTriangleGram c U).det := by
  rw [isBinaryTriangleBasis_iff_gram_det h c hU, ← ZMod.intCast_eq_one_iff_odd]
  change (binaryTriangleGram c U).det = 1 ↔ binaryCast (integralTriangleGram c U).det = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, integralTriangleGram_map_binaryCast]

lemma rationalTriangleGram_eq_scale_integral (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (U : Finset (Face G)) :
    rationalTriangleGram c U =
      (77 : ℚ)⁻¹ • (integralTriangleGram c U).map (Int.castRingHom ℚ) := by
  ext p q
  simp only [rationalTriangleGram, integralTriangleGram, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul]
  let Bp := (c.directions p.1.1).map (Int.castRingHom ℚ)
  let Bq := (c.directions q.1.1).map (Int.castRingHom ℚ)
  have hdot : dotProduct (c.rationalProjectedCols U p) (c.rationalProjectedCols U q) =
      (Bpᵀ * rationalProjection G * Bq) p.2 q.2 := by
    calc dotProduct (c.rationalProjectedCols U p) (c.rationalProjectedCols U q)
        = ((rationalProjection G * Bp)ᵀ * (rationalProjection G * Bq)) p.2 q.2 := by
          simp [Corners.rationalProjectedCols, Bp, Bq, Matrix.mul_apply, Matrix.col, dotProduct,
            mul_comm]
      _ = (Bpᵀ * (rationalProjection G * rationalProjection G) * Bq) p.2 q.2 := by
          rw [Matrix.transpose_mul, rationalProjection_transpose]
          simp only [Matrix.mul_assoc]
      _ = (Bpᵀ * rationalProjection G * Bq) p.2 q.2 := by
          rw [rationalProjection_sq h]
  rw [hdot, rationalProjection, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hmap : (((c.directions p.1.1)ᵀ * liftThree G * c.directions q.1.1).map (Int.castRingHom ℚ))
      p.2 q.2 = (Bpᵀ * (liftThree G).map (Int.castRingHom ℚ) * Bq) p.2 q.2 := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  simpa [Matrix.map_apply] using hmap.symm

theorem isRationalTriangleBasis_of_isBinaryTriangleBasis (h : G.IsSRGWith 99 14 1 2)
    (c : Corners G) {U : Finset (Face G)} (hB : IsBinaryTriangleBasis c U) :
    IsRationalTriangleBasis c U := by
  have hodd : Odd (integralTriangleGram c U).det :=
    (isBinaryTriangleBasis_iff_odd_integralGram_det h c hB.1).mp hB
  have hneZ : (integralTriangleGram c U).det ≠ 0 := odd_nonzero hodd
  have hneQ : (rationalTriangleGram c U).det ≠ 0 := by
    rw [rationalTriangleGram_eq_scale_integral h c U, Matrix.det_smul,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact Int.cast_ne_zero.mpr hneZ
  have hli : LinearIndependent ℚ (c.rationalProjectedCols U) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hmul : rationalTriangleGram c U *ᵥ a = 0 := by
      ext q
      have h0 : dotProduct (c.rationalProjectedCols U q)
          (∑ p : ↥U × Fin 2, a p • c.rationalProjectedCols U p) = 0 := by
        rw [ha, dotProduct_zero]
      rw [dotProduct_sum] at h0
      change ∑ p : ↥U × Fin 2, dotProduct (c.rationalProjectedCols U q)
          (c.rationalProjectedCols U p) * a p = 0
      rw [← h0]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [dotProduct_smul, smul_eq_mul, mul_comm]
    have hunit : IsUnit (rationalTriangleGram c U) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hneQ)
    obtain ⟨u, hu⟩ := hunit
    have hinv := congrArg (fun v => (u⁻¹).val *ᵥ v) hmul
    rw [Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    intro p
    exact congrFun hinv p
  refine ⟨hB.1, hli, ?_⟩
  have hle : Submodule.span ℚ (Set.range (c.rationalProjectedCols U)) ≤
      rationalThreeEigenspace G := by
    rw [← range_rationalProjection_eq_eigenspace h, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨((c.directions p.1.1).map (Int.castRingHom ℚ)).col p.2, by
      ext v
      simp [Corners.rationalProjectedCols, Matrix.mulVec, Matrix.col, Matrix.mul_apply,
        dotProduct]⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_coe, hB.1, Fintype.card_fin,
    finrank_rationalThreeEigenspace h]

theorem exists_rationalTriangleBasis (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    ∃ U : Finset (Face G), IsBinaryTriangleBasis c U ∧ IsRationalTriangleBasis c U := by
  have hodd := odd_card_binaryTriangleBases h c
  have hpos : 0 < (binaryTriangleBases c).card := by
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hpos
  have hB : IsBinaryTriangleBasis c U := (mem_binaryTriangleBases c).mp hU
  exact ⟨U, hB, isRationalTriangleBasis_of_isBinaryTriangleBasis h c hB⟩

theorem exists_rationalTriangleBasis_mem (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (L : Face G) :
    ∃ U : Finset (Face G), L ∈ U ∧ IsBinaryTriangleBasis c U ∧ IsRationalTriangleBasis c U := by
  have hodd := odd_card_singleTriangleBases h c L
  have hpos : 0 < (singleTriangleBases c L).card := by
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hpos
  obtain ⟨hB, hLU⟩ := (mem_singleTriangleBases c L).mp hU
  exact ⟨U, hLU, hB, isRationalTriangleBasis_of_isBinaryTriangleBasis h c hB⟩

theorem exists_rationalTriangleBasis_pair (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M)
    (hgraph : (L.val ∩ M.val).card = 1 ∨ (Disjoint L.val M.val ∧ (crossEdges G L M).card ≤ 1)) :
    ∃ U : Finset (Face G),
      L ∈ U ∧ M ∈ U ∧ IsBinaryTriangleBasis c U ∧ IsRationalTriangleBasis c U := by
  have hodd : Odd (pairTriangleBases c L M).card :=
    (odd_card_pairTriangleBases_iff_graph h c hLM).mpr hgraph
  have hpos : 0 < (pairTriangleBases c L M).card := by
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hpos
  obtain ⟨hB, hLU, hMU⟩ := (mem_pairTriangleBases c L M).mp hU
  exact ⟨U, hLU, hMU, hB, isRationalTriangleBasis_of_isBinaryTriangleBasis h c hB⟩

theorem binary_basis_parity_theorem (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Module.finrank (ZMod 2) (binaryImage G) = 54 ∧
    Odd (binaryTriangleBases c).card ∧
    (∀ L : Face G, Odd (singleTriangleBases c L).card) ∧
    (∀ L M : Face G, L ≠ M →
      ((pairTriangleBases c L M).card : ZMod 2) =
        1 + ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det) ∧
    (∀ L M : Face G, L ≠ M →
      (Odd (pairTriangleBases c L M).card ↔
        (L.val ∩ M.val).card = 1 ∨ (Disjoint L.val M.val ∧ (crossEdges G L M).card ≤ 1)) ∧
      (Even (pairTriangleBases c L M).card ↔
        Disjoint L.val M.val ∧ 2 ≤ (crossEdges G L M).card) ∧
      (Even (pairTriangleBases c L M).card ↔ linked L M)) ∧
    (∀ U : Finset (Face G), IsBinaryTriangleBasis c U → IsRationalTriangleBasis c U) :=
  ⟨finrank_binaryImage h,
   odd_card_binaryTriangleBases h c,
   odd_card_singleTriangleBases h c,
   fun _ _ hLM => card_pairTriangleBases_mod_two h c hLM,
   fun _ _ hLM =>
     ⟨odd_card_pairTriangleBases_iff_graph h c hLM,
      even_card_pairTriangleBases_iff_graph h c hLM,
      even_card_pairTriangleBases_iff_linked h c hLM⟩,
   fun _ hB => isRationalTriangleBasis_of_isBinaryTriangleBasis h c hB⟩

end Conway99.Transport
