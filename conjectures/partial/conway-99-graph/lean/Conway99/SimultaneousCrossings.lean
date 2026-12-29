module

public import Conway99.PlaneTransfer
public import Conway99.SkewPfaffian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

section EigenspaceBasis

def threeEigenspace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (V → ℚ) :=
  LinearMap.ker ((G.adjMatrix ℚ - (3 : ℚ) • (1 : Matrix V V ℚ)).mulVecLin)

lemma mem_threeEigenspace_iff {v : V → ℚ} :
    v ∈ threeEigenspace G ↔ G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v := by
  simp [threeEigenspace, LinearMap.mem_ker, sub_eq_zero]

def IsThreeBasis (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix V (Fin 54) ℚ) : Prop :=
  G.adjMatrix ℚ * Q = (3 : ℚ) • Q ∧
  Function.Injective Q.mulVec ∧
  ∀ v : V → ℚ, G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v → ∃ u : Fin 54 → ℚ, Q *ᵥ u = v

omit [Fintype V] [DecidableEq V] in
lemma edge_map_rat (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (Matrix.of (edge G)).map (Int.castRingHom ℚ) = G.adjMatrix ℚ := by
  ext i j
  simp [edge, _root_.SimpleGraph.adjMatrix_apply]

omit [Fintype V] in
lemma center_map_rat (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (center G).map (Int.castRingHom ℚ) = (3 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ := by
  ext i j
  simp only [Matrix.map_apply, center, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, edge, _root_.SimpleGraph.adjMatrix_apply,
    Int.coe_castRingHom]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;> simp [hij, hadj]

lemma center_mul_lift_rat (h : G.IsSRGWith 99 14 1 2) :
    (center G).map (Int.castRingHom ℚ) * (liftThree G).map (Int.castRingHom ℚ) = 0 := by
  rw [← Matrix.map_mul, lift_center h]
  exact Matrix.map_zero _ (map_zero _)

lemma lift_mulVec_of_eigen (h : G.IsSRGWith 99 14 1 2) {v : V → ℚ}
    (hv : G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v) :
    (liftThree G).map (Int.castRingHom ℚ) *ᵥ v = (77 : ℚ) • v := by
  let f := Int.castRingHom ℚ
  have hdeg : ∀ i : V, ∑ j : V, G.adjMatrix ℚ i j = 14 := by
    intro i
    have hd := degree h i
    have hcast : ((∑ j : V, edge G i j : ℤ) : ℚ) = 14 := by exact_mod_cast hd
    simpa [edge, _root_.SimpleGraph.adjMatrix_apply] using hcast
  have hsum : ∑ i : V, v i = 0 := by
    have h1 : ∑ i : V, (G.adjMatrix ℚ *ᵥ v) i = 3 * ∑ i : V, v i := by
      rw [hv]
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have h2 : ∑ i : V, (G.adjMatrix ℚ *ᵥ v) i = 14 * ∑ i : V, v i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have hsym : ∑ i : V, G.adjMatrix ℚ i j = 14 := by
        have hs : ∑ i : V, G.adjMatrix ℚ i j = ∑ i : V, G.adjMatrix ℚ j i :=
          Finset.sum_congr rfl fun i _ => by simp [_root_.SimpleGraph.adjMatrix_apply, G.adj_comm]
        rw [hs, hdeg j]
      rw [hsym]
    linarith
  have hJ : (constantMatrix V).map f *ᵥ v = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, constantMatrix, hsum]
  have hlift : (liftThree G).map f =
      (11 : ℚ) • G.adjMatrix ℚ + (44 : ℚ) • (1 : Matrix V V ℚ) -
        (2 : ℚ) • (constantMatrix V).map f := by
    ext i j
    simp only [Matrix.map_apply, liftThree, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, edge, _root_.SimpleGraph.adjMatrix_apply,
      constantMatrix, f, Int.coe_castRingHom]
    by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;> simp [hij, hadj] <;> norm_num
  rw [hlift, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, hv, hJ, smul_zero, sub_zero]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma lift_mul_threeBasis (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) :
    (liftThree G).map (Int.castRingHom ℚ) * Q = (77 : ℚ) • Q := by
  ext i j
  have hcol : G.adjMatrix ℚ *ᵥ (fun k => Q k j) = (3 : ℚ) • (fun k => Q k j) := by
    ext k
    have hc := congrFun (congrFun hQ.1 k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc
  have h1 := congrFun (lift_mulVec_of_eigen h hcol) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1

lemma threeBasis_transpose_mul_lift (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) :
    Qᵀ * (liftThree G).map (Int.castRingHom ℚ) = (77 : ℚ) • Qᵀ := by
  have h1 := congrArg Matrix.transpose (lift_mul_threeBasis h hQ)
  have hlt : ((liftThree G).map (Int.castRingHom ℚ))ᵀ = (liftThree G).map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map, lift_transpose]
  rwa [Matrix.transpose_mul, hlt, Matrix.transpose_smul] at h1

theorem threeEigenspace_finrank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (threeEigenspace G) = 54 := by
  let f_cast := Int.castRingHom ℚ
  let Rq : Matrix V V ℚ := (liftThree G).map f_cast
  let P : Matrix V V ℚ := ((77 : ℚ)⁻¹) • Rq
  let T : (V → ℚ) →ₗ[ℚ] (V → ℚ) := P.mulVecLin
  have hRsq : Rq * Rq = (77 : ℚ) • Rq := by
    dsimp only [Rq]
    rw [← Matrix.map_mul, lift_square h, cast_scale]
    rfl
  have hPsq : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hRsq, smul_smul, smul_smul]
    congr 1
    norm_num
  have hT_idem : ∀ v : V → ℚ, T (T v) = T v := by
    intro v
    change P *ᵥ (P *ᵥ v) = P *ᵥ v
    rw [Matrix.mulVec_mulVec, hPsq]
  have hrange : LinearMap.range T = threeEigenspace G := by
    ext v
    rw [LinearMap.mem_range, mem_threeEigenspace_iff]
    constructor
    · rintro ⟨w, rfl⟩
      have hCR : (center G).map f_cast * Rq = 0 := center_mul_lift_rat h
      have hCP : (center G).map f_cast * P = 0 := by
        dsimp only [P]
        rw [Matrix.mul_smul, hCR, smul_zero]
      have hz : (center G).map f_cast *ᵥ (P *ᵥ w) = 0 := by
        rw [Matrix.mulVec_mulVec, hCP, Matrix.zero_mulVec]
      rw [center_map_rat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hz
      exact hz.symm
    · intro hv
      refine ⟨v, ?_⟩
      change P *ᵥ v = v
      dsimp only [P, Rq]
      rw [Matrix.smul_mulVec, lift_mulVec_of_eigen h hv, smul_smul]
      norm_num
  let e : (V → ℚ) ≃ₗ[ℚ] (↥(LinearMap.range T) × ↥(LinearMap.ker T)) :=
    { toFun := fun v =>
        (⟨T v, LinearMap.mem_range_self T v⟩,
         ⟨v - T v, by rw [LinearMap.mem_ker, map_sub, hT_idem, sub_self]⟩)
      invFun := fun p => p.1.1 + p.2.1
      map_add' := fun x y => by ext <;> simp [map_add]; ring
      map_smul' := fun c x => by ext <;> simp [map_smul]; ring
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ => by
        obtain ⟨w, rfl⟩ := hy
        have hz0 : T z = 0 := LinearMap.mem_ker.mp hz
        ext <;> simp [map_add, hT_idem, hz0] }
  have hconj : e.conj T = LinearMap.prodMap LinearMap.id 0 := by
    apply LinearMap.ext
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    obtain ⟨w, rfl⟩ := hy
    have hz0 : T z = 0 := LinearMap.mem_ker.mp hz
    ext <;> simp [LinearEquiv.conj_apply, e, map_add, hT_idem, hz0]
  have htr1 : LinearMap.trace ℚ (V → ℚ) T = (Module.finrank ℚ ↥(LinearMap.range T) : ℚ) := by
    rw [← LinearMap.trace_conj' T e, hconj, LinearMap.trace_prodMap', LinearMap.trace_id,
      map_zero, add_zero]
  have htr2 : LinearMap.trace ℚ (V → ℚ) T = Matrix.trace P := by
    have h := LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ V) T
    have hmat : LinearMap.toMatrix (Pi.basisFun ℚ V) (Pi.basisFun ℚ V) T = P := by
      ext i j
      simp [T, Matrix.mulVec_single]
    rw [h, hmat]
  have htrP : Matrix.trace P = 54 := by
    dsimp only [P, Rq]
    rw [Matrix.trace_smul, smul_eq_mul]
    have htrR : Matrix.trace ((liftThree G).map f_cast) = 4158 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, lift_diagonal]
      simp [Finset.sum_const, Finset.card_univ, h.card, f_cast]
      norm_num
    rw [htrR]
    norm_num
  have hfin : (Module.finrank ℚ ↥(threeEigenspace G) : ℚ) = 54 := by
    rw [← hrange, ← htr1, htr2, htrP]
  exact_mod_cast hfin

theorem exists_threeBasis (h : G.IsSRGWith 99 14 1 2) :
    ∃ Q : Matrix V (Fin 54) ℚ, IsThreeBasis G Q := by
  let b : Module.Basis (Fin 54) ℚ (threeEigenspace G) :=
    Module.finBasisOfFinrankEq ℚ (threeEigenspace G) (threeEigenspace_finrank h)
  let Q : Matrix V (Fin 54) ℚ := Matrix.of fun i j => (b j).1 i
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext i j
    have heig : G.adjMatrix ℚ *ᵥ (b j).1 = (3 : ℚ) • (b j).1 :=
      mem_threeEigenspace_iff.mp (b j).2
    have h1 := congrFun heig i
    simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1
  · intro u₁ u₂ hu
    have hsum : ∑ j : Fin 54, u₁ j • b j = ∑ j : Fin 54, u₂ j • b j := by
      apply Subtype.ext
      ext i
      have hi := congrFun hu i
      simpa [Q, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    have hinj := b.linearIndependent
    have hsub : ∑ j : Fin 54, (u₁ j - u₂ j) • b j = 0 := by
      rw [Finset.sum_congr rfl fun j _ => sub_smul (u₁ j) (u₂ j) (b j),
        Finset.sum_sub_distrib, hsum, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hinj (fun j => u₁ j - u₂ j) hsub
    funext j
    exact sub_eq_zero.mp (h0 j)
  · intro v hv
    let x : threeEigenspace G := ⟨v, mem_threeEigenspace_iff.mpr hv⟩
    refine ⟨b.repr x, ?_⟩
    have hrepr := b.sum_repr x
    ext i
    have hi := congrFun (congrArg Subtype.val hrepr) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    simpa [Q, Matrix.mulVec, dotProduct, mul_comm, x] using hi

end EigenspaceBasis

section CompressedPfaffian

def signInt (s : Finset (Face G)) (L : Face G) : ℤ :=
  if L ∈ s then -1 else 1

def compressedDir (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    Matrix (Fin 54) (Fin 2) ℚ :=
  Qᵀ * (c.directions L).map (Int.castRingHom ℚ)

def compressedForm (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    Matrix (Fin 54) (Fin 54) ℚ :=
  Qᵀ * (c.form L).map (Int.castRingHom ℚ) * Q

lemma compressedForm_eq_rankTwo (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    compressedForm Q c L =
      compressedDir Q c L * quarterR ℚ * (compressedDir Q c L)ᵀ := by
  unfold compressedForm compressedDir Corners.form pencil
  have hq : quarter.map (Int.castRingHom ℚ) = quarterR ℚ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quarter, quarterR]
  simp only [Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_map, hq, Matrix.mul_assoc]

lemma compressedForm_skew (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    (compressedForm Q c L)ᵀ = -compressedForm Q c L := by
  rw [compressedForm_eq_rankTwo, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, quarterR_transpose ℚ, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

def compressedMatrix {R : Type*} [CommRing R] [Algebra ℚ R]
    (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (t : Face G → R) :
    Matrix (Fin 54) (Fin 54) R :=
  ∑ L : Face G, t L • (compressedForm Q c L).map (algebraMap ℚ R)

lemma compressedMatrix_skew {R : Type*} [CommRing R] [Algebra ℚ R]
    (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (t : Face G → R) :
    (compressedMatrix Q c t)ᵀ = -compressedMatrix Q c t := by
  unfold compressedMatrix
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Matrix.transpose_smul, ← Matrix.transpose_map, compressedForm_skew,
    Matrix.map_neg _ (map_neg _), smul_neg]

lemma compressedMatrix_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (hf : ∀ q : ℚ, f (algebraMap ℚ R q) = algebraMap ℚ S q)
    (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (t : Face G → R) :
    (compressedMatrix Q c t).map f = compressedMatrix Q c (f ∘ t) := by
  ext i j
  simp only [compressedMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, Function.comp_apply, hf]

noncomputable def compressedPfaffianPoly (Q : Matrix V (Fin 54) ℚ) (c : Corners G) :
    MvPolynomial (Face G) ℝ :=
  pfaffian (m := 27) (compressedMatrix Q c MvPolynomial.X)

noncomputable def compressedPfaffian (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (t : Face G → ℝ) : ℝ :=
  pfaffian (m := 27) (compressedMatrix Q c t)

lemma eval_compressedPfaffianPoly (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (t : Face G → ℝ) :
    MvPolynomial.eval t (compressedPfaffianPoly Q c) = compressedPfaffian Q c t := by
  unfold compressedPfaffianPoly compressedPfaffian
  rw [pfaffian_eval]
  congr 1
  have h := compressedMatrix_map (MvPolynomial.eval t) (fun q => by
    change MvPolynomial.eval t (MvPolynomial.C (algebraMap ℚ ℝ q)) = algebraMap ℚ ℝ q
    exact MvPolynomial.eval_C _) Q c MvPolynomial.X
  simpa [Function.comp_def] using h

lemma compressedMatrix_X_eq_rankTwo (Q : Matrix V (Fin 54) ℚ) (c : Corners G) :
    compressedMatrix Q c (MvPolynomial.X : Face G → MvPolynomial (Face G) ℝ) =
      ∑ L : Face G, (MvPolynomial.X L : MvPolynomial (Face G) ℝ) •
        ((((compressedDir Q c L).map (algebraMap ℚ ℝ)) * quarterR ℝ *
          ((compressedDir Q c L).map (algebraMap ℚ ℝ))ᵀ).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Face G) ℝ)) := by
  unfold compressedMatrix
  refine Finset.sum_congr rfl fun L _ => ?_
  congr 1
  rw [compressedForm_eq_rankTwo]
  have hq : (quarterR ℚ).map (algebraMap ℚ ℝ) = quarterR ℝ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [quarterR]
  have hcomp : (algebraMap ℚ (MvPolynomial (Face G) ℝ)) =
      (MvPolynomial.C : ℝ →+* MvPolynomial (Face G) ℝ).comp (algebraMap ℚ ℝ) := by
    rfl
  rw [hcomp, RingHom.coe_comp, ← Matrix.map_map]
  congr 1
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hq]

theorem compressedPfaffianPoly_isHomogeneous (Q : Matrix V (Fin 54) ℚ) (c : Corners G) :
    (compressedPfaffianPoly Q c).IsHomogeneous 27 := by
  unfold compressedPfaffianPoly
  rw [compressedMatrix_X_eq_rankTwo]
  exact pfaffian_rankTwo_sum_isHomogeneous (m := 27)
    (fun L => (compressedDir Q c L).map (algebraMap ℚ ℝ))

theorem compressedPfaffianPoly_isMultiaffine (Q : Matrix V (Fin 54) ℚ) (c : Corners G) :
    IsMultiaffine (compressedPfaffianPoly Q c) := by
  unfold compressedPfaffianPoly
  rw [compressedMatrix_X_eq_rankTwo]
  exact pfaffian_rankTwo_sum_isMultiaffine (m := 27)
    (fun L => (compressedDir Q c L).map (algebraMap ℚ ℝ))

lemma compressedMatrix_sign_rat (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (s : Finset (Face G)) :
    compressedMatrix Q c (fun L => (signInt s L : ℚ)) =
      Qᵀ * (c.spin s).map (Int.castRingHom ℚ) * Q := by
  unfold compressedMatrix Corners.spin compressedForm
  have hspin : (∑ L : Face G, if L ∈ s then -c.form L else c.form L).map (Int.castRingHom ℚ) =
      ∑ L : Face G, (signInt s L : ℚ) • (c.form L).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    unfold signInt
    split_ifs <;> simp
  rw [hspin, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

lemma compressedMatrix_sign_real (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (s : Finset (Face G)) :
    compressedMatrix Q c (signVector s) =
      (compressedMatrix Q c (fun L => (signInt s L : ℚ))).map (algebraMap ℚ ℝ) := by
  rw [compressedMatrix_map (algebraMap ℚ ℝ) (fun _ => rfl)]
  congr 1
  funext L
  by_cases hL : L ∈ s <;> simp [signVector, signInt, hL]

lemma whole_compressed_injective (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) (c : Corners G) (s : Finset (Face G)) :
    Function.Injective (compressedMatrix Q c (fun L => (signInt s L : ℚ))).mulVec := by
  rw [compressedMatrix_sign_rat]
  intro u₁ u₂ hu
  have hsub : (Qᵀ * (c.spin s).map (Int.castRingHom ℚ) * Q) *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  set u := u₁ - u₂
  set v : V → ℚ := Q *ᵥ u
  have hv_eigen : G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hQ.1, Matrix.smul_mulVec]
  have hQT_zero : Qᵀ *ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v) = 0 := by
    simpa [v, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hsub
  have hRWv : (liftThree G).map (Int.castRingHom ℚ) *ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v) = 0 := by
    ext i
    have hi_eig : G.adjMatrix ℚ *ᵥ ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) =
        (3 : ℚ) • ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) := by
      have hCR : (center G).map (Int.castRingHom ℚ) * (liftThree G).map (Int.castRingHom ℚ) = 0 :=
        center_mul_lift_rat h
      have hz : (center G).map (Int.castRingHom ℚ) *ᵥ
          ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) = 0 := by
        rw [Matrix.mulVec_mulVec, hCR, Matrix.zero_mulVec]
      rw [center_map_rat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hz
      exact hz.symm
    obtain ⟨w, hw⟩ := hQ.2.2 _ hi_eig
    have hlt : ((liftThree G).map (Int.castRingHom ℚ))ᵀ = (liftThree G).map (Int.castRingHom ℚ) := by
      rw [← Matrix.transpose_map, lift_transpose]
    have hdot : Pi.single i (1 : ℚ) ⬝ᵥ
        ((liftThree G).map (Int.castRingHom ℚ) *ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v)) = 0 := by
      calc Pi.single i (1 : ℚ) ⬝ᵥ
            ((liftThree G).map (Int.castRingHom ℚ) *ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v))
          = ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) ⬝ᵥ
              ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hlt]
        _ = (Q *ᵥ w) ⬝ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v) := by rw [hw]
        _ = w ⬝ᵥ (Qᵀ *ᵥ ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v)) := by
            rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hQT_zero, dotProduct_zero]
    simpa [single_dotProduct] using hdot
  let D : ℕ := ∏ i : V, (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hD_int : ∀ i : V, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * v i := by
    intro i
    have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(v i).num * (q : ℤ), ?_⟩
    have hmul : (v i) * ((v i).den : ℚ) = ((v i).num : ℚ) := Rat.mul_den_eq_num (v i)
    calc (((v i).num * (q : ℤ) : ℤ) : ℚ)
        = ((v i).num : ℚ) * (q : ℚ) := by push_cast; rfl
      _ = ((v i) * ((v i).den : ℚ)) * (q : ℚ) := by rw [hmul]
      _ = (D : ℚ) * v i := by rw [hq]; push_cast; ring
  choose z hz using hD_int
  let Z : Matrix V (Fin 2) ℤ := Matrix.of fun i _ => z i
  have hZ_eigen : Matrix.of (edge G) * Z = (3 : ℤ) • Z := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    have h1 := congrFun hv_eigen i
    have h2 : ((Matrix.of (edge G) * Z) i j : ℚ) = (D : ℚ) * (G.adjMatrix ℚ *ᵥ v) i := by
      simp only [Matrix.mul_apply, Z, Matrix.of_apply, Int.cast_sum, Int.cast_mul, hz,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : (edge G i k : ℚ) = G.adjMatrix ℚ i k := by
        simp [edge, _root_.SimpleGraph.adjMatrix_apply]
      rw [he]
      ring
    rw [h2, h1]
    simp [Z, hz]
    ring
  have hZ_zero : liftThree G * c.spin s * Z = 0 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    have h1 := congrFun hRWv i
    have h2 : ((liftThree G * c.spin s * Z) i j : ℚ) =
        (D : ℚ) * ((liftThree G).map (Int.castRingHom ℚ) *ᵥ
          ((c.spin s).map (Int.castRingHom ℚ) *ᵥ v)) i := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Z, Matrix.of_apply, Int.cast_sum, Int.cast_mul, hz,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.map_apply, Int.coe_castRingHom]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h2, h1]
    simp
  have hZ0 : Z = 0 := c.whole_injective h s hZ_eigen hZ_zero
  have hv0 : v = 0 := by
    ext i
    have hzi : z i = 0 := congrFun (congrFun hZ0 i) 0
    have hdi := hz i
    rw [hzi, Int.cast_zero] at hdi
    exact (mul_eq_zero.mp hdi.symm).resolve_left hD_ne
  have hu0 : u = 0 := hQ.2.1 (by simpa [v] using hv0)
  exact sub_eq_zero.mp hu0

theorem compressedMatrix_det_ne_zero (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) (c : Corners G) (s : Finset (Face G)) :
    (compressedMatrix Q c (signVector s)).det ≠ 0 := by
  have hdet_q : (compressedMatrix Q c (fun L => (signInt s L : ℚ))).det ≠ 0 := by
    have hinj := whole_compressed_injective h hQ c s
    have hunit : IsUnit (compressedMatrix Q c (fun L => (signInt s L : ℚ))) :=
      Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  rw [compressedMatrix_sign_real, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero (algebraMap ℚ ℝ)).mpr hdet_q

theorem compressedPfaffian_ne_zero (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) (c : Corners G) {ε : Face G → ℝ} (hε : IsSignVector ε) :
    compressedPfaffian Q c ε ≠ 0 := by
  let s : Finset (Face G) := Finset.univ.filter fun L => ε L = -1
  have hε_eq : ε = signVector s := by
    funext L
    unfold signVector s
    rcases hε L with h1 | h1
    · have hne : ¬ (1 : ℝ) = -1 := by norm_num
      simp [h1, hne]
    · simp [h1]
  rw [hε_eq]
  intro h0
  have hsq := pfaffian_sq_eq_det (m := 27) (compressedMatrix_skew Q c (signVector s))
  change (compressedPfaffian Q c (signVector s)) ^ 2 = (compressedMatrix Q c (signVector s)).det at hsq
  rw [h0, zero_pow two_ne_zero] at hsq
  exact compressedMatrix_det_ne_zero h hQ c s hsq.symm

noncomputable def pivotalCrossings (Q : Matrix V (Fin 54) ℚ) (c : Corners G)
    (ε : Face G → ℝ) : Finset (Face G) :=
  Finset.univ.filter fun L => compressedPfaffian Q c ε * compressedPfaffian Q c (flipCoord ε L) < 0

lemma pivotalCrossings_eq_pivotalFlips (Q : Matrix V (Fin 54) ℚ) (c : Corners G)
    (ε : Face G → ℝ) :
    pivotalCrossings Q c ε = pivotalFlips (compressedPfaffianPoly Q c) ε := by
  ext L
  simp [pivotalCrossings, pivotalFlips, eval_compressedPfaffianPoly]

theorem compressedPfaffian_weighted_crossings (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G) :
    ∑ s : Finset (Face G),
        |compressedPfaffian Q c (signVector s)| * ((pivotalCrossings Q c (signVector s)).card : ℝ) =
      27 * ∑ s : Finset (Face G), |compressedPfaffian Q c (signVector s)| := by
  have hid := multiaffine_weighted_crossings
    (compressedPfaffianPoly_isHomogeneous Q c)
    (compressedPfaffianPoly_isMultiaffine Q c)
    (fun s => by
      rw [eval_compressedPfaffianPoly]
      exact compressedPfaffian_ne_zero h hQ c (signVector_isSignVector s))
  simpa only [eval_compressedPfaffianPoly, ← pivotalCrossings_eq_pivotalFlips, Nat.cast_ofNat] using hid

theorem simultaneous_pivotal_crossings (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G) :
    ∃ ε : Face G → ℝ, IsSignVector ε ∧ 27 ≤ (pivotalCrossings Q c ε).card := by
  obtain ⟨ε, hε, hcard⟩ := exists_multiaffine_crossings
    (compressedPfaffianPoly_isHomogeneous Q c)
    (compressedPfaffianPoly_isMultiaffine Q c)
    (fun ε hε => by
      rw [eval_compressedPfaffianPoly]
      exact compressedPfaffian_ne_zero h hQ c hε)
  rw [← pivotalCrossings_eq_pivotalFlips] at hcard
  exact ⟨ε, hε, hcard⟩

theorem simultaneous_pivotal_crossings_of_srg (h : G.IsSRGWith 99 14 1 2) :
    ∃ (c : Corners G) (Q : Matrix V (Fin 54) ℚ) (ε : Face G → ℝ),
      IsThreeBasis G Q ∧ IsSignVector ε ∧ 27 ≤ (pivotalCrossings Q c ε).card := by
  obtain ⟨c⟩ := corners_exist G
  obtain ⟨Q, hQ⟩ := exists_threeBasis h
  obtain ⟨ε, hε, hcard⟩ := simultaneous_pivotal_crossings h hQ c
  exact ⟨c, Q, ε, hQ, hε, hcard⟩

end CompressedPfaffian

section DeterminantRatiosAndInteriorCrossings

def crossingFaces (c : Corners G) (s : Finset (Face G)) : Finset (Face G) :=
  Finset.univ.filter fun L => c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) < 0

def Corners.spinAt (c : Corners G) (s : Finset (Face G)) (L : Face G) (t : ℚ) : Matrix V V ℚ :=
  (c.spin s).map (Int.castRingHom ℚ) + (t - (signInt s L : ℚ)) • (c.form L).map (Int.castRingHom ℚ)

lemma compressed_pivot_eq_turn_div_volume (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G)
    (s : Finset (Face G)) (L : Face G) :
    let uL : Matrix (Fin 54) (Fin 2) ℝ := (compressedDir Q c L).map (algebraMap ℚ ℝ)
    let C : Matrix (Fin 54) (Fin 54) ℝ := compressedMatrix Q c (signVector s)
    (uLᵀ * C⁻¹ * uL) 1 0 = (c.turn s L : ℝ) / (c.volume s : ℝ) := by
  intro uL C
  let f := Int.castRingHom ℚ
  let Cq : Matrix (Fin 54) (Fin 54) ℚ := compressedMatrix Q c (fun T => (signInt s T : ℚ))
  let uq : Matrix (Fin 54) (Fin 2) ℚ := compressedDir Q c L
  let Xq : Matrix V (Fin 2) ℚ := (c.response s L).map f
  have hcol_eig : ∀ j : Fin 2, G.adjMatrix ℚ *ᵥ (fun i => Xq i j) = (3 : ℚ) • (fun i => Xq i j) := by
    intro j
    have hz := c.response_center h s L
    rw [center, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hz
    have hzq := congrArg (fun M => M.map f) hz
    rw [Matrix.map_mul, edge_map_rat, cast_scale] at hzq
    ext i
    have hi := congrFun (congrFun hzq i) j
    simpa [Xq, Matrix.mul_apply, Matrix.mulVec, dotProduct, f] using hi.symm
  have hY_ex : ∀ j : Fin 2, ∃ y : Fin 54 → ℚ, Q *ᵥ y = fun i => Xq i j :=
    fun j => hQ.2.2 _ (hcol_eig j)
  choose y hy using hY_ex
  let Y : Matrix (Fin 54) (Fin 2) ℚ := Matrix.of fun k j => y j k
  have hQY : Q * Y = Xq := by
    ext i j
    have hi := congrFun (hy j) i
    simpa [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  have hCq_Y : (77 : ℚ) • (Cq * Y) = (c.volume s : ℚ) • uq := by
    have hact := congrArg (fun M => M.map f) (c.response_action h s L)
    have hrl := congrArg (fun M => M.map f) (c.response_lift h s L)
    simp only [Matrix.map_mul, cast_scale] at hact hrl
    have hrl' : (liftThree G).map f * Xq = (77 : ℚ) • Xq := by
      simpa [Xq, f] using hrl
    have hact' : Qᵀ * ((liftThree G).map f * (c.spin s).map f * (liftThree G).map f * Xq) =
        Qᵀ * ((c.volume s : ℚ) • ((liftThree G).map f * (c.directions L).map f)) := by
      have haxis : (c.axis L).map f = (liftThree G).map f * (c.directions L).map f := by
        unfold Corners.axis
        exact Matrix.map_mul
      rw [haxis] at hact
      simpa [Xq, f] using congrArg (fun M => Qᵀ * M) hact
    have hlhs : Qᵀ * ((liftThree G).map f * (c.spin s).map f * (liftThree G).map f * Xq) =
        (77 : ℚ) • ((77 : ℚ) • (Cq * Y)) := by
      have hassoc : Qᵀ * ((liftThree G).map f * (c.spin s).map f * (liftThree G).map f * Xq) =
          (Qᵀ * (liftThree G).map f) * (c.spin s).map f * ((liftThree G).map f * Xq) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, threeBasis_transpose_mul_lift h hQ, hrl', ← hQY]
      simp only [Matrix.smul_mul, Matrix.mul_smul, compressedMatrix_sign_rat, Cq, Matrix.mul_assoc]
      rfl
    have hrhs : Qᵀ * ((c.volume s : ℚ) • ((liftThree G).map f * (c.directions L).map f)) =
        (77 : ℚ) • ((c.volume s : ℚ) • uq) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, threeBasis_transpose_mul_lift h hQ,
        Matrix.smul_mul, smul_comm]
      rfl
    rw [hlhs, hrhs] at hact'
    exact smul_right_injective _ (by norm_num : (77 : ℚ) ≠ 0) hact'
  have hCq_det : Cq.det ≠ 0 := by
    have hinj := whole_compressed_injective h hQ c s
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj) |>.ne_zero
  have hCq_inv : (c.volume s : ℚ) • (Cq⁻¹ * uq) = (77 : ℚ) • Y := by
    have h1 := congrArg (fun M => Cq⁻¹ * M) hCq_Y
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCq_det), Matrix.one_mul] at h1
    exact h1.symm
  have hblock_q : (c.volume s : ℚ) • (uqᵀ * Cq⁻¹ * uq) = (-(c.turn s L : ℚ)) • quarterR ℚ := by
    have hsp := congrArg (fun M => M.map f) (c.source_pair h s L)
    have hq : quarter.map f = quarterR ℚ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [quarter, quarterR, f]
    simp only [cast_scale, Matrix.map_mul, Matrix.transpose_map, hq] at hsp
    calc (c.volume s : ℚ) • (uqᵀ * Cq⁻¹ * uq)
        = uqᵀ * ((c.volume s : ℚ) • (Cq⁻¹ * uq)) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = uqᵀ * ((77 : ℚ) • Y) := by rw [hCq_inv]
      _ = (77 : ℚ) • (((c.directions L).map f)ᵀ * (Q * Y)) := by
            rw [Matrix.mul_smul]
            simp only [uq, compressedDir, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.mul_assoc]
            rfl
      _ = (77 : ℚ) • (((c.directions L).map f)ᵀ * Xq) := by rw [hQY]
      _ = (-(c.turn s L : ℚ)) • quarterR ℚ := by simpa [Xq, f] using hsp
  have hvol_ne : (c.volume s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
  have hentry_q : (uqᵀ * Cq⁻¹ * uq) 1 0 = (c.turn s L : ℚ) / (c.volume s : ℚ) := by
    have h1 := congrFun (congrFun hblock_q 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, quarterR, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, neg_neg] at h1
    exact (eq_div_iff hvol_ne).mpr (by linarith)
  have hC_eq : C = Cq.map (algebraMap ℚ ℝ) := compressedMatrix_sign_real Q c s
  have hCinv : C⁻¹ = Cq⁻¹.map (algebraMap ℚ ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hC_eq, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hCq_det)]
    exact Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)
  have hblock_r : uLᵀ * C⁻¹ * uL = (uqᵀ * Cq⁻¹ * uq).map (algebraMap ℚ ℝ) := by
    dsimp only [uL, uq]
    rw [hCinv, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rw [hblock_r, Matrix.map_apply, hentry_q]
  simp

theorem compressedPfaffian_update_eq (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G)
    (s : Finset (Face G)) (L : Face G) (t : ℝ) :
    compressedPfaffian Q c (Function.update (signVector s) L t) =
      compressedPfaffian Q c (signVector s) *
        (1 + (t - signVector s L) * ((c.turn s L : ℝ) / (c.volume s : ℝ))) := by
  let uL : Matrix (Fin 54) (Fin 2) ℝ := (compressedDir Q c L).map (algebraMap ℚ ℝ)
  have hmat : compressedMatrix Q c (Function.update (signVector s) L t) =
      compressedMatrix Q c (signVector s) + (t - signVector s L) • (uL * quarterR ℝ * uLᵀ) := by
    unfold compressedMatrix
    have hform : (compressedForm Q c L).map (algebraMap ℚ ℝ) = uL * quarterR ℝ * uLᵀ := by
      rw [compressedForm_eq_rankTwo]
      have hq : (quarterR ℚ).map (algebraMap ℚ ℝ) = quarterR ℝ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [quarterR]
      simp [uL, Matrix.map_mul, Matrix.transpose_map, hq]
    rw [← hform, ← Finset.add_sum_erase _ _ (Finset.mem_univ L),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ L)]
    have hrest :
        ∑ T ∈ Finset.univ.erase L,
          Function.update (signVector s) L t T • (compressedForm Q c T).map (algebraMap ℚ ℝ) =
        ∑ T ∈ Finset.univ.erase L,
          signVector s T • (compressedForm Q c T).map (algebraMap ℚ ℝ) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hT)]
    rw [hrest, Function.update_self, add_right_comm, ← add_smul, add_sub_cancel]
  have hupd := pfaffian_rankTwo_update (m := 27) (compressedMatrix_skew Q c (signVector s))
    (compressedMatrix_det_ne_zero h hQ c s) uL (t - signVector s L)
  have hpiv := compressed_pivot_eq_turn_div_volume h hQ c s L
  dsimp only at hpiv
  unfold compressedPfaffian
  rw [hmat, hupd, hpiv]

theorem compressedPfaffian_flip_ratio (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G)
    (s : Finset (Face G)) (L : Face G) :
    compressedPfaffian Q c (flipCoord (signVector s) L) =
      compressedPfaffian Q c (signVector s) *
        (((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ)) := by
  have h1 := compressedPfaffian_update_eq h hQ c s L (-signVector s L)
  change compressedPfaffian Q c (flipCoord (signVector s) L) = _ at h1
  rw [h1]
  congr 1
  have hvol_ne : (c.volume s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
  have hsg : signVector s L = (signInt s L : ℝ) := by
    unfold signVector signInt
    split_ifs <;> simp
  rw [hsg]
  push_cast
  field_simp [hvol_ne]
  ring

theorem pivotal_iff_det_ratio (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G)
    (s : Finset (Face G)) (L : Face G) :
    L ∈ pivotalCrossings Q c (signVector s) ↔ L ∈ crossingFaces c s := by
  simp only [pivotalCrossings, crossingFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [compressedPfaffian_flip_ratio h hQ c s L]
  have hpf_sq : 0 < (compressedPfaffian Q c (signVector s)) ^ 2 :=
    sq_pos_of_ne_zero (compressedPfaffian_ne_zero h hQ c (signVector_isSignVector s))
  have hvol_sq : 0 < ((c.volume s : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s)))
  have hrew :
      compressedPfaffian Q c (signVector s) *
          (compressedPfaffian Q c (signVector s) *
            (((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ))) =
        (compressedPfaffian Q c (signVector s)) ^ 2 / (c.volume s : ℝ) ^ 2 *
          (((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ)) := by
    have hvol_ne : (c.volume s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
    push_cast
    field_simp [hvol_ne]
  rw [hrew]
  have hpos : 0 < (compressedPfaffian Q c (signVector s)) ^ 2 / (c.volume s : ℝ) ^ 2 :=
    div_pos hpf_sq hvol_sq
  constructor
  · intro hlt
    have hreal : ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ) < 0 :=
      (mul_neg_iff.mp hlt).elim (fun h1 => h1.2) (fun h1 => (not_lt.mpr hpos.le h1.1).elim)
    exact_mod_cast hreal
  · intro hlt
    have hreal : ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ) < 0 := by
      exact_mod_cast hlt
    exact mul_neg_of_pos_of_neg hpos hreal

theorem pivotal_iff_interior_singular_matrix (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G)
    (s : Finset (Face G)) (L : Face G) :
    L ∈ pivotalCrossings Q c (signVector s) ↔
      ∃ t : ℝ, |t| < 1 ∧ (compressedMatrix Q c (Function.update (signVector s) L t)).det = 0 := by
  rw [pivotal_iff_det_ratio h hQ c s L]
  simp only [crossingFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  have hvol_ne : (c.volume s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
  have hturn_ne : (c.turn s L : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_pivot h s L))
  have hpf_ne : compressedPfaffian Q c (signVector s) ≠ 0 :=
    compressedPfaffian_ne_zero h hQ c (signVector_isSignVector s)
  have hsg : signVector s L = (signInt s L : ℝ) := by
    unfold signVector signInt; split_ifs <;> simp
  have hsg_sq : (signInt s L : ℝ) ^ 2 = 1 := by
    unfold signInt; split_ifs <;> norm_num
  have hdet_iff : ∀ t : ℝ,
      (compressedMatrix Q c (Function.update (signVector s) L t)).det = 0 ↔
        t = (signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ) := by
    intro t
    have hsq := pfaffian_sq_eq_det (m := 27)
      (compressedMatrix_skew Q c (Function.update (signVector s) L t))
    change (compressedPfaffian Q c (Function.update (signVector s) L t)) ^ 2 = _ at hsq
    rw [← hsq, sq_eq_zero_iff, compressedPfaffian_update_eq h hQ c s L t, mul_eq_zero,
      or_iff_right hpf_ne, hsg]
    constructor
    · intro h0
      have h1 : (t - (signInt s L : ℝ)) * (c.turn s L : ℝ) = -(c.volume s : ℝ) := by
        have hmul := congrArg (fun x => x * (c.volume s : ℝ)) h0
        field_simp [hvol_ne] at hmul
        linarith
      have h2 : t - (signInt s L : ℝ) = -((c.volume s : ℝ) / (c.turn s L : ℝ)) := by
        rw [← neg_div, eq_div_iff hturn_ne]
        exact h1
      linarith
    · intro ht
      rw [ht]
      field_simp [hturn_ne, hvol_ne]
      ring
  have h1_sub :
      1 - ((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ)) ^ 2 =
        -(((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ)) /
          (c.turn s L : ℝ) ^ 2 := by
    push_cast
    field_simp [hturn_ne]
    nlinarith [hsg_sq]
  have hturn_sq : 0 < (c.turn s L : ℝ) ^ 2 := sq_pos_of_ne_zero hturn_ne
  constructor
  · intro hlt
    refine ⟨(signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ), ?_, (hdet_iff _).mpr rfl⟩
    have hreal : ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ) < 0 := by
      exact_mod_cast hlt
    have hsq_lt : ((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ)) ^ 2 < 1 := by
      have hpos : 0 < -(((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ)) /
          (c.turn s L : ℝ) ^ 2 := div_pos (neg_pos.mpr hreal) hturn_sq
      linarith [h1_sub]
    have habs : |((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ))| ^ 2 < 1 ^ 2 := by
      simpa [sq_abs] using hsq_lt
    nlinarith [abs_nonneg ((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ))]
  · rintro ⟨t, ht_abs, hdet0⟩
    have ht_eq := (hdet_iff t).mp hdet0
    subst ht_eq
    have hsq_lt : ((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ)) ^ 2 < 1 := by
      have h1 : |((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ))| ^ 2 < 1 := by
        nlinarith [abs_nonneg ((signInt s L : ℝ) - (c.volume s : ℝ) / (c.turn s L : ℝ))]
      simpa [sq_abs] using h1
    have hpos : 0 < -(((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ)) /
        (c.turn s L : ℝ) ^ 2 := by linarith [h1_sub]
    have hneg : ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ) < 0 := by
      have hm := mul_pos hpos hturn_sq
      rw [div_mul_cancel₀ _ (ne_of_gt hturn_sq)] at hm
      linarith
    exact_mod_cast hneg

theorem simultaneous_interior_singular_crossings (h : G.IsSRGWith 99 14 1 2)
    {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q) (c : Corners G) :
    ∃ (ε : Face G → ℝ) (S : Finset (Face G)),
      IsSignVector ε ∧ 27 ≤ S.card ∧
      ∀ L ∈ S,
        compressedPfaffian Q c ε * compressedPfaffian Q c (flipCoord ε L) < 0 ∧
        ∃ t : ℝ, |t| < 1 ∧
          (compressedMatrix Q c (Function.update ε L t)).det = 0 := by
  obtain ⟨ε, hε, hcard⟩ := simultaneous_pivotal_crossings h hQ c
  let s : Finset (Face G) := Finset.univ.filter fun L => ε L = -1
  have hε_eq : ε = signVector s := by
    funext L
    unfold signVector s
    rcases hε L with h1 | h1
    · have hne : ¬ (1 : ℝ) = -1 := by norm_num
      simp [h1, hne]
    · simp [h1]
  refine ⟨ε, pivotalCrossings Q c ε, hε, hcard, fun L hL => ?_⟩
  refine ⟨(Finset.mem_filter.mp hL).2, ?_⟩
  rw [hε_eq] at hL ⊢
  exact (pivotal_iff_interior_singular_matrix h hQ c s L).mp hL

lemma spinAt_compressed (Q : Matrix V (Fin 54) ℚ) (c : Corners G)
    (s : Finset (Face G)) (L : Face G) (t : ℚ) :
    Qᵀ * c.spinAt s L t * Q =
      compressedMatrix Q c (Function.update (fun T => (signInt s T : ℚ)) L t) := by
  unfold Corners.spinAt
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← compressedMatrix_sign_rat]
  unfold compressedMatrix
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ L)]
  have hrest :
      ∑ T ∈ Finset.univ.erase L,
        Function.update (fun T => (signInt s T : ℚ)) L t T •
          (compressedForm Q c T).map (algebraMap ℚ ℚ) =
      ∑ T ∈ Finset.univ.erase L,
        (signInt s T : ℚ) • (compressedForm Q c T).map (algebraMap ℚ ℚ) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hT)]
  rw [hrest, Function.update_self]
  have hL : (compressedForm Q c L).map (algebraMap ℚ ℚ) =
      Qᵀ * (c.form L).map (Int.castRingHom ℚ) * Q := by
    ext i j; simp [compressedForm]
  rw [hL, add_right_comm, ← add_smul, add_sub_cancel]

theorem crossing_iff_interior_singular_compression (h : G.IsSRGWith 99 14 1 2)
    (c : Corners G) (s : Finset (Face G)) (L : Face G) :
    L ∈ crossingFaces c s ↔
      ∃ t : ℚ, |t| < 1 ∧ ∃ v : V → ℚ, v ≠ 0 ∧ G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v ∧
        (liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ v) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_threeBasis h
  have hsing_iff : ∀ t : ℚ,
      (∃ v : V → ℚ, v ≠ 0 ∧ G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v ∧
        (liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ v) = 0) ↔
      (compressedMatrix Q c (Function.update (fun T => (signInt s T : ℚ)) L t)).det = 0 := by
    intro t
    let Mq := compressedMatrix Q c (Function.update (fun T => (signInt s T : ℚ)) L t)
    have hMq : Mq = Qᵀ * c.spinAt s L t * Q := (spinAt_compressed Q c s L t).symm
    have hdet_iff_ker : Mq.det = 0 ↔ ∃ u : Fin 54 → ℚ, u ≠ 0 ∧ Mq *ᵥ u = 0 := by
      constructor
      · intro hdet0
        by_contra hnone
        push Not at hnone
        have hinj : Function.Injective Mq.mulVec := by
          intro u₁ u₂ hu
          by_contra hne
          exact hnone (u₁ - u₂) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hu, sub_self])
        have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
        exact hunit.ne_zero hdet0
      · rintro ⟨u, hu_ne, hu0⟩
        by_contra hdet_ne
        have hinj : Function.Injective Mq.mulVec :=
          Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr hdet_ne))
        exact hu_ne (hinj (by simpa [Matrix.mulVec_zero] using hu0))
    rw [hdet_iff_ker]
    constructor
    · rintro ⟨v, hv_ne, hv_eig, hRWv⟩
      obtain ⟨u, hu⟩ := hQ.2.2 v hv_eig
      have hu_ne : u ≠ 0 := by
        rintro rfl
        exact hv_ne (by simpa using hu.symm)
      refine ⟨u, hu_ne, ?_⟩
      rw [hMq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu]
      have h77 : (77 : ℚ) • (Qᵀ *ᵥ (c.spinAt s L t *ᵥ v)) = 0 := by
        calc (77 : ℚ) • (Qᵀ *ᵥ (c.spinAt s L t *ᵥ v))
            = ((77 : ℚ) • Qᵀ) *ᵥ (c.spinAt s L t *ᵥ v) := by rw [Matrix.smul_mulVec]
          _ = (Qᵀ * (liftThree G).map (Int.castRingHom ℚ)) *ᵥ (c.spinAt s L t *ᵥ v) := by
                rw [threeBasis_transpose_mul_lift h hQ]
          _ = Qᵀ *ᵥ ((liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ v)) := by
                rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hRWv, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp h77).resolve_left (by norm_num)
    · rintro ⟨u, hu_ne, hu0⟩
      refine ⟨Q *ᵥ u, fun hv0 => hu_ne (hQ.2.1 (by simpa using hv0)), ?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, hQ.1, Matrix.smul_mulVec]
      · have hQT0 : Qᵀ *ᵥ (c.spinAt s L t *ᵥ (Q *ᵥ u)) = 0 := by
          simpa [hMq, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hu0
        ext i
        have hi_eig : G.adjMatrix ℚ *ᵥ ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) =
            (3 : ℚ) • ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) := by
          have hCR : (center G).map (Int.castRingHom ℚ) * (liftThree G).map (Int.castRingHom ℚ) = 0 :=
            center_mul_lift_rat h
          have hz : (center G).map (Int.castRingHom ℚ) *ᵥ
              ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) = 0 := by
            rw [Matrix.mulVec_mulVec, hCR, Matrix.zero_mulVec]
          rw [center_map_rat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            sub_eq_zero] at hz
          exact hz.symm
        obtain ⟨w, hw⟩ := hQ.2.2 _ hi_eig
        have hlt : ((liftThree G).map (Int.castRingHom ℚ))ᵀ = (liftThree G).map (Int.castRingHom ℚ) := by
          rw [← Matrix.transpose_map, lift_transpose]
        have hdot : Pi.single i (1 : ℚ) ⬝ᵥ
            ((liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ (Q *ᵥ u))) = 0 := by
          calc Pi.single i (1 : ℚ) ⬝ᵥ
                ((liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ (Q *ᵥ u)))
              = ((liftThree G).map (Int.castRingHom ℚ) *ᵥ Pi.single i 1) ⬝ᵥ
                  (c.spinAt s L t *ᵥ (Q *ᵥ u)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hlt]
            _ = (Q *ᵥ w) ⬝ᵥ (c.spinAt s L t *ᵥ (Q *ᵥ u)) := by rw [hw]
            _ = w ⬝ᵥ (Qᵀ *ᵥ (c.spinAt s L t *ᵥ (Q *ᵥ u))) := by
                rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
            _ = 0 := by rw [hQT0, dotProduct_zero]
        simpa [single_dotProduct] using hdot
  have hcast_det : ∀ t : ℚ,
      (compressedMatrix Q c (Function.update (fun T => (signInt s T : ℚ)) L t)).det = 0 ↔
      (compressedMatrix Q c (Function.update (signVector s) L (t : ℝ))).det = 0 := by
    intro t
    have hmap : compressedMatrix Q c (Function.update (signVector s) L (t : ℝ)) =
        (compressedMatrix Q c (Function.update (fun T => (signInt s T : ℚ)) L t)).map
          (algebraMap ℚ ℝ) := by
      rw [compressedMatrix_map (algebraMap ℚ ℝ) (fun _ => rfl)]
      congr 1
      funext T
      by_cases hTL : T = L
      · subst hTL; simp
      · simp only [Function.update_of_ne hTL, Function.comp_apply, signVector, signInt]
        split_ifs <;> simp
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_eq_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).symm
  constructor
  · intro hL
    have hpiv : L ∈ pivotalCrossings Q c (signVector s) :=
      (pivotal_iff_det_ratio h hQ c s L).mpr hL
    let t₀ : ℚ := (signInt s L : ℚ) - (c.volume s : ℚ) / (c.turn s L : ℚ)
    have hdet_r : (compressedMatrix Q c (Function.update (signVector s) L (t₀ : ℝ))).det = 0 := by
      have hsq := pfaffian_sq_eq_det (m := 27)
        (compressedMatrix_skew Q c (Function.update (signVector s) L (t₀ : ℝ)))
      change (compressedPfaffian Q c (Function.update (signVector s) L (t₀ : ℝ))) ^ 2 = _ at hsq
      rw [← hsq, compressedPfaffian_update_eq h hQ c s L (t₀ : ℝ)]
      have hsg : signVector s L = (signInt s L : ℝ) := by
        unfold signVector signInt; split_ifs <;> simp
      have hvol_ne : (c.volume s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
      have hturn_ne : (c.turn s L : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_pivot h s L))
      have hzero : 1 + ((t₀ : ℝ) - signVector s L) * ((c.turn s L : ℝ) / (c.volume s : ℝ)) = 0 := by
        rw [hsg]
        dsimp only [t₀]
        push_cast
        field_simp [hturn_ne, hvol_ne]
        ring
      rw [hzero, mul_zero, zero_pow two_ne_zero]
    have ht₀_abs : |t₀| < 1 := by
      have hlt : c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) < 0 := by
        simpa [crossingFaces] using hL
      have hsg_sq : (signInt s L : ℚ) ^ 2 = 1 := by unfold signInt; split_ifs <;> norm_num
      have hturn_ne : (c.turn s L : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_pivot h s L))
      have h1_sub : 1 - t₀ ^ 2 =
          -(((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℚ)) /
            (c.turn s L : ℚ) ^ 2 := by
        dsimp only [t₀]
        push_cast
        field_simp [hturn_ne]
        nlinarith [hsg_sq]
      have hq_neg : ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℚ) < 0 := by
        exact_mod_cast hlt
      have hsq_lt : t₀ ^ 2 < 1 := by
        have hpos : 0 < -(((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℚ)) /
            (c.turn s L : ℚ) ^ 2 := div_pos (neg_pos.mpr hq_neg) (sq_pos_of_ne_zero hturn_ne)
        linarith [h1_sub]
      have habs : |t₀| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq_lt
      nlinarith [abs_nonneg t₀]
    exact ⟨t₀, ht₀_abs, (hsing_iff t₀).mpr ((hcast_det t₀).mpr hdet_r)⟩
  · rintro ⟨t, ht_abs, hsing⟩
    have hdet_r : (compressedMatrix Q c (Function.update (signVector s) L (t : ℝ))).det = 0 :=
      (hcast_det t).mp ((hsing_iff t).mp hsing)
    have ht_abs_r : |(t : ℝ)| < 1 := by exact_mod_cast ht_abs
    exact (pivotal_iff_det_ratio h hQ c s L).mp
      ((pivotal_iff_interior_singular_matrix h hQ c s L).mpr ⟨(t : ℝ), ht_abs_r, hdet_r⟩)

end DeterminantRatiosAndInteriorCrossings

section DirectDeterminantRatioProof

lemma odd_sub_two_mul_ne_zero {a b c : ℤ} (ha : Odd a) : a - 2 * b * c ≠ 0 := by
  intro h0
  have hev : Even a := ⟨b * c, by linarith⟩
  exact (Int.not_even_iff_odd.mpr ha) hev

lemma Corners.spin_symmDiff (c : Corners G) (s : Finset (Face G)) (L : Face G) :
    c.spin (symmDiff s {L}) = c.spin s - (2 * signInt s L) • c.form L := by
  by_cases hL : L ∈ s
  · have hsd : symmDiff s {L} = s.erase L := by
      ext T
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hTL : T = L
      · subst hTL; simp [hL]
      · simp [hTL]
    have hins : insert L (s.erase L) = s := Finset.insert_erase hL
    have hflip := c.spin_flip (s := s.erase L) (L := L) (Finset.notMem_erase L s)
    rw [hins] at hflip
    rw [hsd]
    simp only [signInt, hL, ↓reduceIte]
    have h2 : c.spin (s.erase L) = c.spin s + (2 : ℤ) • c.form L := by
      rw [hflip]; abel
    rw [h2]
    module
  · have hsd : symmDiff s {L} = insert L s := by
      ext T
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hTL : T = L
      · subst hTL; simp [hL]
      · simp [hTL]
    rw [hsd]
    simp only [signInt, hL, ↓reduceIte, mul_one]
    exact c.spin_flip hL

lemma Corners.compress_symmDiff (c : Corners G) (s : Finset (Face G)) (L : Face G) :
    compress G (c.spin (symmDiff s {L})) =
      compress G (c.spin s) - (2 * signInt s L) • pencil (c.axis L) := by
  rw [c.spin_symmDiff, compress, compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, c.lift_form, add_sub_assoc]

lemma Corners.volume_flip_any (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    c.volume (symmDiff s {L}) * c.volume s =
      (c.volume s - 2 * signInt s L * c.turn s L) ^ 2 := by
  rw [volume, c.compress_symmDiff]
  have hd := odd_nonzero (c.odd_det h s)
  have hsk := compressed_skew h (c.spin_skew s) hd (c.axis_center h L)
  have ha := det_add_plane_int hd (c.axis L)
    ((-2 * signInt s L) • (quarter * (c.axis L)ᵀ))
  have hmat : compress G (c.spin s) + c.axis L * ((-2 * signInt s L) • (quarter * (c.axis L)ᵀ)) =
      compress G (c.spin s) - (2 * signInt s L) • pencil (c.axis L) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← show pencil (c.axis L) =
      c.axis L * quarter * (c.axis L)ᵀ from rfl]
    simp only [neg_mul, neg_smul, ← sub_eq_add_neg]
  rw [hmat, Matrix.smul_mul, Matrix.smul_mul, plane_scalar hsk, smul_smul, ← add_smul,
    Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at ha
  change (compress G (c.spin s) - (2 * signInt s L) • pencil (c.axis L)).det * c.volume s =
    (c.volume s + (-2 * signInt s L) * c.turn s L) ^ 2 at ha
  linarith [ha]

lemma Corners.flip_numerator_eq (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    let s' := symmDiff s {L}
    c.volume s' - 2 * signInt s' L * c.turn s' L =
      c.volume s - 2 * signInt s L * c.turn s L := by
  intro s'
  let M := compress G (c.spin s)
  let M' := compress G (c.spin s')
  let U := c.axis L
  let D := c.volume s
  let D' := c.volume s'
  let a := c.turn s L
  let a' := c.turn s' L
  let ε := signInt s L
  have hε' : signInt s' L = -ε := by
    dsimp only [s', ε, signInt]
    by_cases hL : L ∈ s <;> simp [Finset.mem_symmDiff, Finset.mem_singleton, hL]
  have hM' : M' = M - (2 * ε) • pencil U := c.compress_symmDiff s L
  have hMX' : M' * c.response s' L = D' • U := image_action U
  have hstep : M.adjugate * (M' * c.response s' L) = D' • c.response s L := by
    rw [hMX', Matrix.mul_smul]
    rfl
  have hlhs : M.adjugate * (M' * c.response s' L) =
      D • c.response s' L - (2 * ε * a') • c.response s L := by
    rw [hM', Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have hp : M.adjugate * (pencil U * c.response s' L) = a' • c.response s L := by
      unfold pencil
      rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.mul_assoc quarter,
        c.response_pair h s' L, Matrix.mul_smul, quarter_square,
        Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_one, smul_neg, neg_smul, neg_neg,
        Matrix.mul_smul]
      rfl
    rw [hp, smul_smul]
  have hvec : D • c.response s' L = (D' + 2 * ε * a') • c.response s L := by
    rw [hlhs] at hstep
    rw [add_smul]
    exact eq_add_of_sub_eq hstep
  have hturn_rel : D * a' = (D' + 2 * ε * a') * a := by
    have hmul := congrArg (fun Z => (Uᵀ * Z) 1 0) hvec
    dsimp only [U] at hmul
    rw [Matrix.mul_smul, Matrix.mul_smul, c.response_pair h s' L, c.response_pair h s L] at hmul
    simp only [Matrix.smul_apply, smul_eq_mul, quarter, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, neg_neg] at hmul
    exact hmul
  have hvol_eq : D' * D = (D - 2 * ε * a) ^ 2 := c.volume_flip_any h s L
  have hr_ne : D - 2 * ε * a ≠ 0 := odd_sub_two_mul_ne_zero (c.odd_det h s)
  have hDa' : D * a' = (D - 2 * ε * a) * a := by
    have h1 : (D * a') * (D - 2 * ε * a) = (D - 2 * ε * a) ^ 2 * a := by
      calc (D * a') * (D - 2 * ε * a)
          = D * (a' * (D - 2 * ε * a)) := by ring
        _ = D * (D' * a) := by congr 1; linarith [hturn_rel]
        _ = (D' * D) * a := by ring
        _ = (D - 2 * ε * a) ^ 2 * a := by rw [hvol_eq]
    have h2 : (D * a') * (D - 2 * ε * a) = ((D - 2 * ε * a) * a) * (D - 2 * ε * a) := by
      linarith [h1]
    exact mul_right_cancel₀ hr_ne h2
  have hD_ne : D ≠ 0 := odd_nonzero (c.odd_det h s)
  have hD_mul : D * (D' + 2 * ε * a') = D * (D - 2 * ε * a) := by
    calc D * (D' + 2 * ε * a')
        = D' * D + 2 * ε * (D * a') := by ring
      _ = (D - 2 * ε * a) ^ 2 + 2 * ε * ((D - 2 * ε * a) * a) := by rw [hvol_eq, hDa']
      _ = D * (D - 2 * ε * a) := by ring
  have hfin := mul_left_cancel₀ hD_ne hD_mul
  rw [hε']
  linarith [hfin]

theorem Corners.sum_signed_turn (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) :
    ∑ L : Face G, signInt s L * c.turn s L = 27 * c.volume s := by
  let M := compress G (c.spin s)
  let R := liftThree G
  have hRM : R * M = (77 : ℤ) • (R * c.spin s * R) := by
    dsimp only [M, R, compress]
    rw [Matrix.mul_add, center_lift h, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      lift_square h, Matrix.smul_mul, Matrix.smul_mul]
  have htrR : Matrix.trace R = 4158 := by
    simp only [Matrix.trace, Matrix.diag, R, lift_diagonal, Finset.sum_const, Finset.card_univ,
      h.card]
    norm_num
  have htr1 : 77 * Matrix.trace (M.adjugate * (R * c.spin s * R)) = 4158 * c.volume s := by
    calc 77 * Matrix.trace (M.adjugate * (R * c.spin s * R))
        = Matrix.trace ((77 : ℤ) • (M.adjugate * (R * c.spin s * R))) := by
            rw [Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace (M.adjugate * (R * M)) := by rw [← Matrix.mul_smul, hRM]
      _ = Matrix.trace ((M * M.adjugate) * R) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (M.adjugate * R) M, ← Matrix.mul_assoc]
      _ = Matrix.trace ((c.volume s • (1 : Matrix V V ℤ)) * R) := by rw [Matrix.mul_adjugate]; rfl
      _ = c.volume s * Matrix.trace R := by
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      _ = 4158 * c.volume s := by rw [htrR]; ring
  have hRWR : R * c.spin s * R = ∑ L : Face G, signInt s L • pencil (c.axis L) := by
    unfold Corners.spin
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    unfold signInt
    split_ifs
    · rw [Matrix.mul_neg, Matrix.neg_mul, c.lift_form, neg_one_smul]
    · rw [c.lift_form, one_smul]
  have htr2 : Matrix.trace (M.adjugate * (R * c.spin s * R)) =
      2 * ∑ L : Face G, signInt s L * c.turn s L := by
    rw [hRWR, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hterm : Matrix.trace (M.adjugate * pencil (c.axis L)) = 2 * c.turn s L := by
      unfold pencil
      have hcyc : Matrix.trace (M.adjugate * (c.axis L * quarter * (c.axis L)ᵀ)) =
          Matrix.trace (((c.axis L)ᵀ * M.adjugate * c.axis L) * quarter) := by
        rw [← Matrix.mul_assoc M.adjugate, Matrix.trace_mul_comm, Matrix.mul_assoc,
          Matrix.mul_assoc]
      rw [hcyc]
      have hpair : (c.axis L)ᵀ * M.adjugate * c.axis L = (-c.turn s L) • quarter := by
        simpa [M, Corners.response, Matrix.mul_assoc] using c.response_pair h s L
      rw [hpair, Matrix.smul_mul, quarter_square, smul_neg, neg_smul, neg_neg,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [mul_comm]
    rw [hterm]
    ring
  linarith

theorem Corners.weighted_crossings_sqrt_det (c : Corners G) (h : G.IsSRGWith 99 14 1 2) :
    ∑ s : Finset (Face G), Real.sqrt |(c.volume s : ℝ)| * ((crossingFaces c s).card : ℝ) =
      27 * ∑ s : Finset (Face G), Real.sqrt |(c.volume s : ℝ)| := by
  let w : Finset (Face G) → ℝ := fun s => Real.sqrt |(c.volume s : ℝ)|
  have hw_pos : ∀ s, 0 < w s := fun s =>
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))))
  have hpoint : ∀ s L,
      w s * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) =
        (w s - w (flipSetEquiv L s)) / 2 +
          if L ∈ crossingFaces c s then w (flipSetEquiv L s) else 0 := by
    intro s L
    let s' := flipSetEquiv L s
    have hD_ne : (c.volume s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
    have hflip := c.volume_flip_any h s L
    have hflip_r : |(c.volume s' : ℝ)| * |(c.volume s : ℝ)| =
        |((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ)| ^ 2 := by
      have hc : ((c.volume s' * c.volume s : ℤ) : ℝ) =
          (((c.volume s - 2 * signInt s L * c.turn s L) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hflip
      have habs := congrArg abs hc
      push_cast at habs
      simpa [abs_mul, abs_pow] using habs
    have hw_mul : w s' * w s = |((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ)| := by
      dsimp only [w]
      rw [← Real.sqrt_mul (abs_nonneg _), hflip_r, Real.sqrt_sq (abs_nonneg _)]
    have hratio_abs : |((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ)| =
        w s' / w s := by
      rw [abs_div, ← hw_mul]
      have hw_sq : w s * w s = |(c.volume s : ℝ)| := Real.mul_self_sqrt (abs_nonneg _)
      rw [← hw_sq]
      field_simp [ne_of_gt (hw_pos s)]
    have hmem : L ∈ crossingFaces c s ↔
        ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) < 0 := by
      simp only [crossingFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv_neg :
          ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) < 0 ↔
          ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ) < 0 := by
        rw [div_neg_iff]
        have hrew : ((c.volume s * (c.volume s - 2 * signInt s L * c.turn s L) : ℤ) : ℝ) =
            (c.volume s : ℝ) * ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) := by push_cast; rfl
        rw [hrew, mul_neg_iff]
        tauto
      rw [hdiv_neg]
      exact_mod_cast Iff.rfl
    have hrho_ne : ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr (odd_sub_two_mul_ne_zero (c.odd_det h s))) hD_ne
    have hval : 1 - 2 * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) =
        ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) := by
      push_cast
      field_simp [hD_ne]
    have h3 : w s * (1 - 2 * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ)) =
        w s - 2 * (w s * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ)) := by
      ring
    by_cases hL : L ∈ crossingFaces c s
    · have hneg := hmem.mp hL
      have hrho : ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) =
          -(w s' / w s) := by
        rw [← hratio_abs, abs_of_neg hneg, neg_neg]
      simp only [hL, ↓reduceIte]
      have hw_ne := ne_of_gt (hw_pos s)
      have h2 : w s * (1 - 2 * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ)) = -w s' := by
        rw [hval, hrho]
        field_simp [hw_ne]
      linarith
    · have hpos : 0 < ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) :=
        lt_of_le_of_ne (not_lt.mp (fun hlt => hL (hmem.mpr hlt))) hrho_ne.symm
      have hrho : ((c.volume s - 2 * signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) =
          w s' / w s := by
        rw [← hratio_abs, abs_of_pos hpos]
      simp only [hL, ↓reduceIte, add_zero]
      have hw_ne := ne_of_gt (hw_pos s)
      have h2 : w s * (1 - 2 * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ)) = w s' := by
        rw [hval, hrho]
        field_simp [hw_ne]
      linarith
  have hsymm : ∀ s L, L ∈ crossingFaces c (flipSetEquiv L s) ↔ L ∈ crossingFaces c s := by
    intro s L
    simp only [crossingFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [flipSetEquiv_apply]
    have hnum := c.flip_numerator_eq h s L
    dsimp only at hnum
    have hvol := c.volume_flip_any h s L
    have hprod_pos : 0 < c.volume (symmDiff s {L}) * c.volume s := by
      rw [hvol]
      exact sq_pos_of_ne_zero (odd_sub_two_mul_ne_zero (c.odd_det h s))
    rw [hnum]
    constructor <;> intro hlt
    · nlinarith
    · nlinarith
  change ∑ s : Finset (Face G), w s * ((crossingFaces c s).card : ℝ) =
    27 * ∑ s : Finset (Face G), w s
  symm
  calc 27 * ∑ s : Finset (Face G), w s
      = ∑ s : Finset (Face G), w s * (27 : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s : Finset (Face G), ∑ L : Face G,
          w s * ((signInt s L * c.turn s L : ℤ) : ℝ) / (c.volume s : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hsum := c.sum_signed_turn h s
          have hsum_r : ∑ L : Face G, ((signInt s L * c.turn s L : ℤ) : ℝ) = 27 * (c.volume s : ℝ) := by
            exact_mod_cast hsum
          have hD_ne : (c.volume s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s))
          rw [← Finset.sum_div, ← Finset.mul_sum, hsum_r]
          field_simp [hD_ne]
    _ = ∑ s : Finset (Face G), ∑ L : Face G,
          ((w s - w (flipSetEquiv L s)) / 2 +
            if L ∈ crossingFaces c s then w (flipSetEquiv L s) else 0) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun L _ => hpoint s L
    _ = ∑ L : Face G, ∑ s : Finset (Face G),
          ((w s - w (flipSetEquiv L s)) / 2 +
            if L ∈ crossingFaces c s then w (flipSetEquiv L s) else 0) := Finset.sum_comm
    _ = ∑ L : Face G, ∑ s : Finset (Face G),
          if L ∈ crossingFaces c s then w s else 0 := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.sum_add_distrib]
          have hzero : ∑ s : Finset (Face G), (w s - w (flipSetEquiv L s)) / 2 = 0 := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib,
              Equiv.sum_comp (flipSetEquiv L) w, sub_self, zero_div]
          have hswap :
              ∑ s : Finset (Face G), (if L ∈ crossingFaces c s then w (flipSetEquiv L s) else 0) =
                ∑ s : Finset (Face G), (if L ∈ crossingFaces c s then w s else 0) := by
            have h1 := Equiv.sum_comp (flipSetEquiv L)
              (fun s => if L ∈ crossingFaces c s then w s else 0)
            refine Eq.trans ?_ h1
            refine Finset.sum_congr rfl fun s _ => ?_
            exact if_congr (hsymm s L).symm rfl rfl
          rw [hzero, zero_add, hswap]
    _ = ∑ s : Finset (Face G), ∑ L : Face G,
          if L ∈ crossingFaces c s then w s else 0 := Finset.sum_comm
    _ = ∑ s : Finset (Face G), w s * ((crossingFaces c s).card : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem Corners.simultaneous_interior_crossings (c : Corners G) (h : G.IsSRGWith 99 14 1 2) :
    ∃ s : Finset (Face G), 27 ≤ (crossingFaces c s).card ∧
      ∀ L ∈ crossingFaces c s, ∃ t : ℚ, |t| < 1 ∧
        ∃ v : V → ℚ, v ≠ 0 ∧ G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v ∧
          (liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ v) = 0 := by
  obtain ⟨s, hs⟩ := exists_of_weighted_average_eq
    (fun s => Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (odd_nonzero (c.odd_det h s)))))
    (c.weighted_crossings_sqrt_det h)
  exact ⟨s, hs, fun L hL => (crossing_iff_interior_singular_compression h c s L).mp hL⟩

end DirectDeterminantRatioProof

end Conway99.Transport
