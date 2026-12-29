module

public import Conway99.CrossingSpan
public import Conway99.SkewPfaffian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

section EigenspaceBasis

def IsThreeBasis (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Q : Matrix V (Fin 54) ℚ) : Prop :=
  LinearIndependent ℚ Q.col ∧ Submodule.span ℚ (Set.range Q.col) = threeSpace G

omit [DecidableEq V] in
lemma IsThreeBasis.preimage {Q : Matrix V (Fin 54) ℚ} (hQ : IsThreeBasis G Q)
    (v : V → ℚ) (hv : G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v) : ∃ u, Q *ᵥ u = v := by
  have h := mem_threeSpace.mpr hv
  rw [← hQ.2, ← Matrix.range_mulVecLin] at h
  exact h

theorem exists_threeBasis (h : G.IsSRGWith 99 14 1 2) :
    ∃ Q : Matrix V (Fin 54) ℚ, IsThreeBasis G Q := by
  have e := frame_exists G
  rw [threeSpace_finrank h] at e
  exact e

lemma lift_mul_threeBasis (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) :
    (liftThree G).map (Int.castRingHom ℚ) * Q = (77 : ℚ) • Q := by
  rw [lift_projector, Matrix.smul_mul]
  congr 1
  ext i j
  have hmem : Q.col j ∈ threeSpace G := by
    rw [← hQ.2]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact congrFun (TriangleForest.projE_mulVec_of_mem_eigenspaceE h hmem) i

lemma threeBasis_transpose_mul_lift (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) :
    Qᵀ * (liftThree G).map (Int.castRingHom ℚ) = (77 : ℚ) • Qᵀ := by
  have h1 := congrArg Matrix.transpose (lift_mul_threeBasis h hQ)
  have hlt : ((liftThree G).map (Int.castRingHom ℚ))ᵀ = (liftThree G).map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map, lift_transpose]
  rwa [Matrix.transpose_mul, hlt, Matrix.transpose_smul] at h1

end EigenspaceBasis

section CompressedPfaffian

def signInt (s : Finset (Face G)) (L : Face G) : ℤ :=
  if L ∈ s then -1 else 1

def compressedDir (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    Matrix (Fin 54) (Fin 2) ℚ :=
  c.restriction Q L

def compressedForm (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    Matrix (Fin 54) (Fin 54) ℚ :=
  Qᵀ * (c.form L).map (Int.castRingHom ℚ) * Q

lemma compressedForm_eq_rankTwo (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (L : Face G) :
    compressedForm Q c L =
      compressedDir Q c L * quarterR ℚ * (compressedDir Q c L)ᵀ := by
  exact (c.restriction_form Q L).symm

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
  have he : (fun L => (signInt s L : ℚ)) = orientation s := by
    funext L
    simp [signInt, orientation, apply_ite (Int.cast : ℤ → ℚ)]
  rw [he, ← c.sheet_restriction]
  unfold compressedMatrix sheet combination
  refine sum_congr rfl fun L _ => ?_
  rw [c.restriction_form]
  rfl

lemma compressedMatrix_sign_real (Q : Matrix V (Fin 54) ℚ) (c : Corners G) (s : Finset (Face G)) :
    compressedMatrix Q c (signVector s) =
      (compressedMatrix Q c (fun L => (signInt s L : ℚ))).map (algebraMap ℚ ℝ) := by
  rw [compressedMatrix_map (algebraMap ℚ ℝ) (fun _ => rfl)]
  congr 1
  funext L
  by_cases hL : L ∈ s <;> simp [signVector, signInt, hL]

lemma compressed_sign_regular (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) (c : Corners G) (s : Finset (Face G)) :
    (compressedMatrix Q c (fun L => (signInt s L : ℚ))).det ≠ 0 := by
  rw [compressedMatrix_sign_rat, ← c.sheet_restriction]
  exact c.sheet_regular h Q hQ.1 hQ.2 s

theorem compressedMatrix_det_ne_zero (h : G.IsSRGWith 99 14 1 2) {Q : Matrix V (Fin 54) ℚ}
    (hQ : IsThreeBasis G Q) (c : Corners G) (s : Finset (Face G)) :
    (compressedMatrix Q c (signVector s)).det ≠ 0 := by
  rw [compressedMatrix_sign_real, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero (algebraMap ℚ ℝ)).mpr (compressed_sign_regular h hQ c s)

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
    rw [Matrix.map_mul, edge_cast, cast_scale] at hzq
    ext i
    have hi := congrFun (congrFun hzq i) j
    simpa [Xq, Matrix.mul_apply, Matrix.mulVec, dotProduct, f] using hi.symm
  have hY_ex : ∀ j : Fin 2, ∃ y : Fin 54 → ℚ, Q *ᵥ y = fun i => Xq i j :=
    fun j => hQ.preimage _ (hcol_eig j)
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
  have hCq_det : Cq.det ≠ 0 := compressed_sign_regular h hQ c s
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
            simp only [uq, compressedDir, Corners.restriction, Matrix.transpose_mul, Matrix.transpose_transpose,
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
    change _ ↔ Mq.det = 0
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨v, hv_ne, hv_eig, hRWv⟩
      obtain ⟨u, hu⟩ := hQ.preimage v hv_eig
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
      refine ⟨Q *ᵥ u, fun hv0 => hu_ne (Matrix.mulVec_injective_iff.mpr hQ.1 (by simpa using hv0)), ?_, ?_⟩
      · exact mem_threeSpace.mp (frame_member hQ.2 _)
      · have hQT0 : Qᵀ *ᵥ (c.spinAt s L t *ᵥ (Q *ᵥ u)) = 0 := by
          simpa [hMq, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hu0
        funext i
        apply orthogonal_range Q hQT0
        rw [Matrix.range_mulVecLin, hQ.2]
        exact lift_row h i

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

theorem Corners.simultaneous_interior_crossings (c : Corners G) (h : G.IsSRGWith 99 14 1 2) :
    ∃ s : Finset (Face G), 27 ≤ (crossingFaces c s).card ∧
      ∀ L ∈ crossingFaces c s, ∃ t : ℚ, |t| < 1 ∧
        ∃ v : V → ℚ, v ≠ 0 ∧ G.adjMatrix ℚ *ᵥ v = (3 : ℚ) • v ∧
          (liftThree G).map (Int.castRingHom ℚ) *ᵥ (c.spinAt s L t *ᵥ v) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_threeBasis h
  obtain ⟨s, hs⟩ := exists_of_weighted_average_eq
    (fun s => abs_pos.mpr (compressedPfaffian_ne_zero h hQ c (signVector_isSignVector s)))
    (compressedPfaffian_weighted_crossings h hQ c)
  have he : pivotalCrossings Q c (signVector s) = crossingFaces c s := by
    ext L
    exact pivotal_iff_det_ratio h hQ c s L
  rw [he] at hs
  exact ⟨s, hs, fun L hL => (crossing_iff_interior_singular_compression h c s L).mp hL⟩

end Conway99.Transport
