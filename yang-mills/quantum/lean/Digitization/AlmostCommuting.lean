module

public import MassGap.QuantumRigidity.SUNHaar
public import MassGap.QuantumRigidity.SUNCap
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix Set Finset Real
open YMMassGap.SUNRigidity

namespace Digitization.AlmostCommuting

private theorem frob_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      ∑ i : Fin n, ∑ j : Fin n, ‖(A * B) i j‖ ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, ‖A i k‖ ^ 2) * (∑ k : Fin n, ‖B k j‖ ^ 2) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [Matrix.mul_apply]
        have h1 : ‖∑ k : Fin n, A i k * B k j‖ ≤ ∑ k : Fin n, ‖A i k‖ * ‖B k j‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
      _ = (∑ i : Fin n, ∑ k : Fin n, ‖A i k‖ ^ 2) * (∑ k : Fin n, ∑ j : Fin n, ‖B k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1; exact Finset.sum_comm
  nlinarith [norm_nonneg (A * B), mul_nonneg (norm_nonneg A) (norm_nonneg B)]

private theorem frob_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem frob_unitary_mul_left {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : ‖U.val * A‖ = ‖A‖ := by
  have hsq : ‖U.val * A‖ ^ 2 = ‖A‖ ^ 2 := by
    have h1 := congrArg Complex.re (Matrix.frobenius_norm_sq_eq_trace (U.val * A))
    have h2 := congrArg Complex.re (Matrix.frobenius_norm_sq_eq_trace A)
    have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    have htr : ((U.val * A) * (U.val * A)ᴴ).trace = (A * Aᴴ).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.trace_mul_comm (U.val * A), ← mul_assoc,
        mul_assoc Aᴴ, hUU, mul_one, Matrix.trace_mul_comm]
    rw [htr] at h1
    have hh1 : ((‖U.val * A‖ ^ 2 : ℝ) : ℂ).re = (A * Aᴴ).trace.re := by
      rw [Complex.ofReal_pow]; exact h1
    have hh2 : ((‖A‖ ^ 2 : ℝ) : ℂ).re = (A * Aᴴ).trace.re := by
      rw [Complex.ofReal_pow]; exact h2
    rw [Complex.ofReal_re] at hh1 hh2
    exact hh1.trans hh2.symm
  nlinarith [norm_nonneg (U.val * A), norm_nonneg A]

private theorem frob_unitary_mul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : ‖A * U.val‖ = ‖A‖ := by
  have h1 : ‖(A * U.val)ᴴ‖ = ‖A * U.val‖ := Matrix.frobenius_norm_conjTranspose _
  have h2 : ‖Aᴴ‖ = ‖A‖ := Matrix.frobenius_norm_conjTranspose _
  rw [← h1, Matrix.conjTranspose_mul, ← h2]
  exact frob_unitary_mul_left ⟨U.valᴴ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property)⟩ Aᴴ

private theorem frob_unitary_mul_right_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : ‖A * U.valᴴ‖ = ‖A‖ :=
  frob_unitary_mul_right A ⟨U.valᴴ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property)⟩

private theorem frob_unitary_norm {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖U.val‖ = Real.sqrt (n : ℝ) := by
  have h1 : ‖U.val‖ = ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
    simpa using frob_unitary_mul_left U (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [h1]
  have hsq : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ^ 2 = (n : ℝ) := by
    rw [frob_sq_eq]
    have hrow (i : Fin n) : ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp [hrow]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

theorem unitary_diagonalize {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (Q : Matrix.unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ),
      (∀ i, ‖lam i‖ = 1) ∧ U.val = Q.val * Matrix.diagonal lam * Q.valᴴ := by
  classical
  let H1 : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℝ) : ℂ) • (U.val + U.valᴴ)
  let H2 : Matrix (Fin n) (Fin n) ℂ := (-Complex.I / 2 : ℂ) • (U.val - U.valᴴ)
  have hH1 : H1.IsHermitian := by
    change H1ᴴ = H1
    ext i j
    simp [H1, add_comm]
  have hH2 : H2.IsHermitian := by
    change H2ᴴ = H2
    dsimp [H2]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_div₀, star_neg,
      Complex.star_def, Complex.conj_I, star_ofNat]
    ring
  have hUU1 : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hUU2 : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hcomm : Commute H1 H2 := by
    dsimp [H1, H2, Commute, SemiconjBy]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
    congr 2
    have h1 : (U.val + U.valᴴ) * (U.val - U.valᴴ) = U.val * U.val - U.valᴴ * U.valᴴ := by
      rw [add_mul, mul_sub, mul_sub, hUU1, hUU2]; abel
    have h2 : (U.val - U.valᴴ) * (U.val + U.valᴴ) = U.val * U.val - U.valᴴ * U.valᴴ := by
      rw [sub_mul, mul_add, mul_add, hUU1, hUU2]; abel
    rw [h1, h2]
  have hU_eq : U.val = H1 + Complex.I • H2 := by
    ext i j
    simp only [H1, H2, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * this
    have hcast : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
    rw [hcast, ← mul_assoc, hI]
    ring
  let T1 : Module.End ℂ (EuclideanSpace ℂ (Fin n)) := Matrix.toEuclideanLin H1
  let T2 : Module.End ℂ (EuclideanSpace ℂ (Fin n)) := Matrix.toEuclideanLin H2
  have hT1 : T1.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH1
  have hT2 : T2.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH2
  have hTcomm : Commute T1 T2 := by
    dsimp [T1, T2, Commute, SemiconjBy]
    ext v i
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M *ᵥ v.ofLp) i) hcomm.eq
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h1
  let S : ℂ × ℂ → Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    fun μ => Module.End.eigenspace T1 μ.2 ⊓ Module.End.eigenspace T2 μ.1
  have hdecomp : DirectSum.IsInternal S :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hT1 hT2 hTcomm
  have horth := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT1 hT2
  let b0 := hdecomp.collectedBasis (fun μ : ℂ × ℂ => (stdOrthonormalBasis ℂ (S μ)).toBasis)
  have _ : Finite (Σ μ : ℂ × ℂ, Fin (Module.finrank ℂ (S μ))) := Module.Finite.finite_basis b0
  let _ : Fintype (Σ μ : ℂ × ℂ, Fin (Module.finrank ℂ (S μ))) := Fintype.ofFinite _
  have hb0_orth : Orthonormal ℂ b0 := by
    simpa [b0] using horth.orthonormal_sigma_orthonormal
      (show ∀ μ : ℂ × ℂ, Orthonormal ℂ (stdOrthonormalBasis ℂ (S μ)).toBasis by
        intro μ; exact (stdOrthonormalBasis ℂ (S μ)).orthonormal)
  let σ : Fin n ≃ (Σ μ : ℂ × ℂ, Fin (Module.finrank ℂ (S μ))) :=
    Fintype.equivOfCardEq (by
      have h1 := Module.finrank_eq_card_basis b0
      simp only [finrank_euclideanSpace_fin] at h1
      rw [Fintype.card_fin]
      exact h1)
  let ob : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    (b0.reindex σ.symm).toOrthonormalBasis (by
      have : ⇑(b0.reindex σ.symm) = b0 ∘ σ := by
        funext i; simp [Module.Basis.reindex_apply]
      rw [this]
      exact hb0_orth.comp σ σ.injective)
  let Q : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix ob.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary ob⟩
  let lam : Fin n → ℂ := fun j => (σ j).1.2 + Complex.I * (σ j).1.1
  have hob_mem (j : Fin n) : ob j ∈ S (σ j).1 := by
    have h1 : ob j = b0 (σ j) := by
      simp [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.reindex_apply]
    rw [h1]
    simp only [b0, DirectSum.IsInternal.collectedBasis_coe]
    exact ((stdOrthonormalBasis ℂ (S (σ j).1)) (σ j).2).property
  have hU_eig (j : Fin n) : U.val *ᵥ (ob j).ofLp = lam j • (ob j).ofLp := by
    have hmem := hob_mem j
    have he1 : T1 (ob j) = (σ j).1.2 • ob j := Module.End.mem_eigenspace_iff.mp hmem.1
    have he2 : T2 (ob j) = (σ j).1.1 • ob j := Module.End.mem_eigenspace_iff.mp hmem.2
    have hm1 : H1 *ᵥ (ob j).ofLp = (σ j).1.2 • (ob j).ofLp := by
      simpa [T1, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp he1
    have hm2 : H2 *ᵥ (ob j).ofLp = (σ j).1.1 • (ob j).ofLp := by
      simpa [T2, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp he2
    rw [hU_eq, Matrix.add_mulVec, hm1, Matrix.smul_mulVec, hm2]
    ext i
    simp [lam, add_mul, mul_assoc]
  have hlam_norm (j : Fin n) : ‖lam j‖ = 1 := by
    have hnorm1 : ‖ob j‖ = 1 := ob.orthonormal.1 j
    have hsq : ∑ i : Fin n, ‖(U.val *ᵥ (ob j).ofLp) i‖ ^ 2 = ∑ i : Fin n, ‖(ob j).ofLp i‖ ^ 2 := by
      have hvec : ∀ v : Fin n → ℂ, (∑ i : Fin n, star (v i) * v i) = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        intro v
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      have hdot : dotProduct (star (U.val *ᵥ (ob j).ofLp)) (U.val *ᵥ (ob j).ofLp) =
          dotProduct (star (ob j).ofLp) (ob j).ofLp := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU2, Matrix.vecMul_one]
      have hre := congrArg Complex.re hdot
      simp only [dotProduct, Pi.star_apply] at hre
      rw [hvec, hvec, Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    have hnorm_ob : ∑ i : Fin n, ‖(ob j).ofLp i‖ ^ 2 = 1 := by
      have h1 : ‖ob j‖ ^ 2 = ∑ i : Fin n, ‖(ob j).ofLp i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [← h1, hnorm1, one_pow]
    rw [hU_eig j] at hsq
    have hlhs : ∑ i : Fin n, ‖(lam j • (ob j).ofLp) i‖ ^ 2 = ‖lam j‖ ^ 2 * ∑ i : Fin n, ‖(ob j).ofLp i‖ ^ 2 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [hlhs, hnorm_ob, mul_one] at hsq
    nlinarith [norm_nonneg (lam j)]
  have hQ_col (j : Fin n) : Q.val *ᵥ Pi.single j (1 : ℂ) = (ob j).ofLp := by
    ext i
    simp [Q, Matrix.mulVec_single, Module.Basis.toMatrix_apply]
  have hUQ : U.val * Q.val = Q.val * Matrix.diagonal lam := by
    ext i j
    have h1 := congrArg (fun v : Fin n → ℂ => v i) (by
      calc
        (U.val * Q.val) *ᵥ Pi.single j (1 : ℂ) = U.val *ᵥ (Q.val *ᵥ Pi.single j 1) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = U.val *ᵥ (ob j).ofLp := by rw [hQ_col j]
        _ = lam j • (ob j).ofLp := hU_eig j
        _ = lam j • (Q.val *ᵥ Pi.single j 1) := by rw [hQ_col j]
        _ = Q.val *ᵥ (lam j • Pi.single j 1) := (Matrix.mulVec_smul _ _ _).symm
        _ = Q.val *ᵥ (Matrix.diagonal lam *ᵥ Pi.single j 1) := by
          congr 1; ext k; by_cases hk : k = j <;> simp [Matrix.mulVec_diagonal, hk]
        _ = (Q.val * Matrix.diagonal lam) *ᵥ Pi.single j 1 := Matrix.mulVec_mulVec _ _ _)
    simpa [Matrix.mulVec_single] using h1
  refine ⟨Q, lam, hlam_norm, ?_⟩
  have hQQ : Q.val * Q.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Q.property
  calc
    U.val = U.val * (Q.val * Q.valᴴ) := by rw [hQQ, mul_one]
    _ = (U.val * Q.val) * Q.valᴴ := (mul_assoc _ _ _).symm
    _ = Q.val * Matrix.diagonal lam * Q.valᴴ := by rw [hUQ]

theorem frob_polar_correction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hnear : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A‖ ≤ δ) :
    ∃ W : Matrix.unitaryGroup (Fin n) ℂ, ‖W.val - A‖ ≤ δ := by
  have hH : (Aᴴ * A).IsHermitian := by
    change (Aᴴ * A)ᴴ = Aᴴ * A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let V := hH.eigenvectorUnitary
  let ev := hH.eigenvalues
  have hspec : Aᴴ * A = V.val * Matrix.diagonal (fun i => (ev i : ℂ)) * V.valᴴ := by
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hev_diff : ∑ i : Fin n, (1 - ev i) ^ 2 = ‖(1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A‖ ^ 2 := by
    have hV1 : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
    have hrew : (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A =
        V.val * Matrix.diagonal (fun i => ((1 - ev i : ℝ) : ℂ)) * V.valᴴ := by
      rw [hspec]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = V.val * Matrix.diagonal (fun _ => (1 : ℂ)) * V.valᴴ := by
        simp [Matrix.diagonal_one, hV1]
      conv_lhs => rw [h1]
      rw [← sub_mul, ← mul_sub, Matrix.diagonal_sub]
      congr 2; ext i; simp
    rw [hrew, frob_unitary_mul_right_conj, frob_unitary_mul_left, frob_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hev_bound (i : Fin n) : |1 - ev i| ≤ δ := by
    have hsq : (1 - ev i) ^ 2 ≤ δ ^ 2 := by
      calc
        (1 - ev i) ^ 2 ≤ ∑ k : Fin n, (1 - ev k) ^ 2 :=
          Finset.single_le_sum (f := fun k => (1 - ev k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = ‖(1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A‖ ^ 2 := hev_diff
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnear 2
    nlinarith [abs_nonneg (1 - ev i), sq_abs (1 - ev i)]
  have hev_pos (i : Fin n) : 0 < ev i := by
    have h1 := (abs_le.mp (hev_bound i)).2
    linarith
  let P_inv : Matrix (Fin n) (Fin n) ℂ :=
    V.val * Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) * V.valᴴ
  let P_sqrt : Matrix (Fin n) (Fin n) ℂ :=
    V.val * Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)) * V.valᴴ
  have hV_l : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hV_r : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
  have hP_inv_H : P_invᴴ = P_inv := by
    dsimp [P_inv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, mul_assoc]
    have hds : star (fun i : Fin n => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) =
        fun i : Fin n => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) := by
      funext i; simp
    rw [hds]
  have hP_prod : P_inv * (Aᴴ * A) * P_inv = 1 := by
    dsimp [P_inv]
    rw [hspec]
    have hmid : (V.val * Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) * V.valᴴ) *
        (V.val * Matrix.diagonal (fun i => (ev i : ℂ)) * V.valᴴ) *
        (V.val * Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) * V.valᴴ) =
        V.val * (Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (ev i : ℂ)) *
          Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ))) * V.valᴴ := by
      simp only [mul_assoc]
      congr 1; congr 1
      rw [← mul_assoc V.valᴴ V.val, hV_l, one_mul, ← mul_assoc V.valᴴ V.val, hV_l, one_mul]
    rw [hmid, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin n => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) * (ev i : ℂ) * (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) =
        fun _ => (1 : ℂ) := by
      funext i
      have hs : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
      have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_pos i).le
      have hreal : (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 :=
        calc
          (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
              = (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i) * Real.sqrt (ev i)) * (Real.sqrt (ev i))⁻¹ := by
                rw [hsq]
          _ = 1 := by field_simp [hs]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal, Complex.ofReal_one]
    rw [hdiag, Matrix.diagonal_one, mul_one, hV_r]
  have hW_mem : A * P_inv ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hP_inv_H]
    simpa [mul_assoc] using hP_prod
  let W : Matrix.unitaryGroup (Fin n) ℂ := ⟨A * P_inv, hW_mem⟩
  have hW_P : W.val * P_sqrt = A := by
    change A * P_inv * P_sqrt = A
    rw [mul_assoc]
    have h1 : P_inv * P_sqrt = 1 := by
      dsimp [P_inv, P_sqrt]
      have hmid : (V.val * Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) * V.valᴴ) *
          (V.val * Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)) * V.valᴴ) =
          V.val * (Matrix.diagonal (fun i => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ))) * V.valᴴ := by
        simp only [mul_assoc]
        congr 1; congr 1
        rw [← mul_assoc V.valᴴ V.val, hV_l, one_mul]
      rw [hmid, Matrix.diagonal_mul_diagonal]
      have hdiag : (fun i : Fin n => (((Real.sqrt (ev i))⁻¹ : ℝ) : ℂ) * (Real.sqrt (ev i) : ℂ)) =
          fun _ => (1 : ℂ) := by
        funext i
        have hs : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one]
      rw [hdiag, Matrix.diagonal_one, mul_one, hV_r]
    rw [h1, mul_one]
  refine ⟨W, ?_⟩
  have hdiff : W.val - A = W.val * (1 - P_sqrt) := by rw [mul_sub, mul_one, hW_P]
  rw [hdiff, frob_unitary_mul_left]
  have hsq : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - P_sqrt‖ ^ 2 ≤ δ ^ 2 := by
    have hrew : (1 : Matrix (Fin n) (Fin n) ℂ) - P_sqrt =
        V.val * Matrix.diagonal (fun i => ((1 - Real.sqrt (ev i) : ℝ) : ℂ)) * V.valᴴ := by
      dsimp [P_sqrt]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = V.val * Matrix.diagonal (fun _ => (1 : ℂ)) * V.valᴴ := by
        simp [Matrix.diagonal_one, hV_r]
      conv_lhs => rw [h1]
      rw [← sub_mul, ← mul_sub, Matrix.diagonal_sub]
      congr 2; ext i; simp
    rw [hrew, frob_unitary_mul_right_conj, frob_unitary_mul_left, frob_sq_eq]
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        ‖(Matrix.diagonal (fun k : Fin n => ((1 - Real.sqrt (ev k) : ℝ) : ℂ))) i j‖ ^ 2 =
        ∑ i : Fin n, (1 - Real.sqrt (ev i)) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum]
    have hterm (i : Fin n) : (1 - Real.sqrt (ev i)) ^ 2 ≤ (1 - ev i) ^ 2 := by
      have hsq_ev : Real.sqrt (ev i) ^ 2 = ev i := Real.sq_sqrt (hev_pos i).le
      have hfac : 1 - ev i = (1 - Real.sqrt (ev i)) * (1 + Real.sqrt (ev i)) := by nlinarith
      rw [hfac, mul_pow]
      have hge1 : 1 ≤ (1 + Real.sqrt (ev i)) ^ 2 := by nlinarith [Real.sqrt_nonneg (ev i)]
      nlinarith [sq_nonneg (1 - Real.sqrt (ev i))]
    calc
      ∑ i : Fin n, (1 - Real.sqrt (ev i)) ^ 2 ≤ ∑ i : Fin n, (1 - ev i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = ‖(1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A‖ ^ 2 := hev_diff
      _ ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnear 2
  nlinarith [norm_nonneg ((1 : Matrix (Fin n) (Fin n) ℂ) - P_sqrt)]

private theorem norm_exp_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hreal : Complex.exp ((x : ℂ) * Complex.I) - 1 =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) * ((2 * Real.sin (x / 2) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have hcos := Real.cos_two_mul (x / 2)
    have hsin := Real.sin_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at hcos hsin
    apply Complex.ext
    · simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re]
      nlinarith [hcos, Real.sin_sq_add_cos_sq (x / 2)]
    · simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im]
      linarith [hsin]
  rw [hreal, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

theorem central_det_correction {n : ℕ} (hn : 1 ≤ n)
    (U V : Matrix.unitaryGroup (Fin n) ℂ) (hdetU : U.val.det = 1)
    (hdiag : ∃ (Q : Matrix.unitaryGroup (Fin n) ℂ) (μ : Fin n → ℂ),
      (∀ i, ‖μ i‖ = 1) ∧ U.valᴴ * V.val = Q.val * Matrix.diagonal μ * Q.valᴴ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (ω • V.val).det = 1 ∧
      ω • V.val ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ‖ω • V.val - V.val‖ ≤ (Real.pi / 2) * ‖V.val - U.val‖ := by
  obtain ⟨Q, μ, hμ1, hX⟩ := hdiag
  have hQ1 : Q.val * Q.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Q.property
  have hQ2 : Q.valᴴ * Q.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.property
  have hdetX : V.val.det = ∏ i : Fin n, μ i := by
    have h1 : (U.valᴴ * V.val).det = V.val.det := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, hdetU, star_one, one_mul]
    rw [← h1, hX, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdetQ : Q.val.det * Q.valᴴ.det = 1 := by
      rw [← Matrix.det_mul, hQ1, Matrix.det_one]
    rw [mul_comm Q.val.det, mul_assoc, hdetQ, mul_one]
  have hdet_norm : ‖V.val.det‖ = 1 := by
    rw [hdetX, norm_prod]; simp [hμ1]
  let θ := Complex.arg V.val.det
  let ω : ℂ := Complex.exp ((-(θ / (n : ℝ)) : ℝ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]; exact Complex.norm_exp_ofReal_mul_I _
  have hVdet_eq : V.val.det = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I V.val.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hω_pow : ω ^ n = (V.val.det)⁻¹ := by
    dsimp [ω]
    rw [← Complex.exp_natCast_mul, hVdet_eq, ← Complex.exp_neg]
    congr 1
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    field_simp [hn_ne]
  have hdet_new : (ω • V.val).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hω_pow, inv_mul_cancel₀ (by
      intro h; rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm)]
  have hunit_new : ω • V.val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hωs : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hω_norm]
      simp
    have hV1 : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
    rw [hωs, one_smul, hV1]
  refine ⟨ω, hω_norm, hdet_new, hunit_new, ?_⟩
  have hω_sub : ‖ω - 1‖ ≤ |θ| / (n : ℝ) := by
    rw [show ‖ω - 1‖ = 2 * |Real.sin (-(θ / (n : ℝ)) / 2)| from norm_exp_mul_I_sub_one (-(θ / (n : ℝ)))]
    have hsin_le : |Real.sin (-(θ / (n : ℝ)) / 2)| ≤ |-(θ / (n : ℝ)) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_neg, abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
    linarith
  have hθ_le : |θ| ≤ (Real.pi / 2) * ‖V.val.det - 1‖ := by
    have harg_le : |θ| ≤ Real.pi := Complex.abs_arg_le_pi V.val.det
    have hnorm_eq : ‖V.val.det - 1‖ = 2 * |Real.sin (θ / 2)| := by
      rw [hVdet_eq]; exact norm_exp_mul_I_sub_one θ
    rw [hnorm_eq]
    have hjordan : (2 / Real.pi) * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have hsin_abs : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      have harg_b := abs_le.mp harg_le
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos, harg_b.2]))]
      · rw [abs_of_nonpos h, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg,
          abs_of_nonpos (by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(θ / 2) by linarith)
              (by linarith [Real.pi_pos, harg_b.1])
            rw [Real.sin_neg] at this; linarith)]
    rw [hsin_abs]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ Real.pi)
    field_simp [hpi.ne'] at hmul
    linarith
  have hdet_diff : ‖V.val.det - 1‖ ≤ Real.sqrt (n : ℝ) * ‖V.val - U.val‖ := by
    have hprod_diff : ∀ (s : Finset (Fin n)), ‖∏ i ∈ s, μ i - 1‖ ≤ ∑ i ∈ s, ‖μ i - 1‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hsp : μ a * ∏ i ∈ t, μ i - 1 = (μ a - 1) * ∏ i ∈ t, μ i + (∏ i ∈ t, μ i - 1) := by ring
        rw [hsp]
        have hp1 : ‖∏ i ∈ t, μ i‖ = 1 := by rw [norm_prod]; simp [hμ1]
        calc
          _ ≤ ‖(μ a - 1) * ∏ i ∈ t, μ i‖ + ‖∏ i ∈ t, μ i - 1‖ := norm_add_le _ _
          _ = ‖μ a - 1‖ * 1 + ‖∏ i ∈ t, μ i - 1‖ := by rw [norm_mul, hp1]
          _ ≤ ‖μ a - 1‖ + ∑ i ∈ t, ‖μ i - 1‖ := by linarith
    have hcs : ∑ i : Fin n, ‖μ i - 1‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, ‖μ i - 1‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ => (1 : ℝ)) (fun i => ‖μ i - 1‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      rw [← Real.sqrt_mul (Nat.cast_nonneg n), ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact Real.sqrt_le_sqrt h1
    have hX_norm : ∑ i : Fin n, ‖μ i - 1‖ ^ 2 = ‖V.val - U.val‖ ^ 2 := by
      have hrew : U.valᴴ * (V.val - U.val) = Q.val * Matrix.diagonal (fun i => μ i - 1) * Q.valᴴ := by
        have hU2 : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
        rw [mul_sub, hU2, hX]
        have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = Q.val * Matrix.diagonal (fun _ => (1 : ℂ)) * Q.valᴴ := by
          simp [Matrix.diagonal_one, hQ1]
        conv_lhs => rw [h1]
        rw [← sub_mul, ← mul_sub, Matrix.diagonal_sub]
      have hn1 : ‖U.valᴴ * (V.val - U.val)‖ = ‖V.val - U.val‖ :=
        frob_unitary_mul_left ⟨U.valᴴ, Matrix.mem_unitaryGroup_iff.mpr (by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff'.mp U.property)⟩ _
      rw [← hn1, hrew, frob_unitary_mul_right_conj, frob_unitary_mul_left, frob_sq_eq]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal]
      · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hdetX]
    refine (hprod_diff Finset.univ).trans (hcs.trans ?_)
    rw [hX_norm, Real.sqrt_sq (norm_nonneg _)]
  have hsub_norm : ‖ω • V.val - V.val‖ = ‖ω - 1‖ * Real.sqrt (n : ℝ) := by
    have h1 : ω • V.val - V.val = (ω - 1) • V.val := by rw [sub_smul, one_smul]
    rw [h1, norm_smul, frob_unitary_norm]
  rw [hsub_norm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    ‖ω - 1‖ * Real.sqrt (n : ℝ)
        ≤ (|θ| / (n : ℝ)) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hω_sub (Real.sqrt_nonneg _)
    _ ≤ (((Real.pi / 2) * (Real.sqrt (n : ℝ) * ‖V.val - U.val‖)) / (n : ℝ)) * Real.sqrt (n : ℝ) := by
      gcongr
      exact hθ_le.trans (mul_le_mul_of_nonneg_left hdet_diff (by positivity))
    _ = (Real.pi / 2) * ‖V.val - U.val‖ := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc
        Real.pi / 2 * (Real.sqrt (n : ℝ) * ‖V.val - U.val‖) / (n : ℝ) * Real.sqrt (n : ℝ)
            = (Real.pi / 2) * ‖V.val - U.val‖ * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ)) := by ring
        _ = (Real.pi / 2) * ‖V.val - U.val‖ := by rw [hsq, div_self hn_pos.ne', mul_one]

theorem eigenvalue_cluster_partition {n : ℕ} (lam : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (cls : Fin n → Fin n),
      (∀ i, cls (cls i) = cls i) ∧
      (∀ i j, cls i = cls j → ‖lam i - lam j‖ ≤ ((n - 1 : ℕ) : ℝ) * r) ∧
      (∀ i j, cls i ≠ cls j → r < ‖lam i - lam j‖) := by
  classical
  let adj : Fin n → Fin n → Prop := fun i j => ‖lam i - lam j‖ ≤ r
  let eqv : Fin n → Fin n → Prop := Relation.ReflTransGen adj
  have heqv_symm : ∀ {i j}, eqv i j → eqv j i := by
    intro i j h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by
        dsimp [adj] at hstep ⊢; rwa [norm_sub_rev])) ih
  have hdist : ∀ i j, eqv i j → ‖lam i - lam j‖ ≤ ((n - 1 : ℕ) : ℝ) * r := by
    intro i j h
    have hex : ∃ l : List (Fin n), l.Nodup ∧ l.head? = some i ∧ l.getLast? = some j ∧
        ∀ m (hm : m + 1 < l.length), adj l[m] l[m + 1] := by
      have hpath : ∃ l : List (Fin n), l.head? = some i ∧ l.getLast? = some j ∧
          ∀ m (hm : m + 1 < l.length), adj l[m] l[m + 1] := by
        induction h with
        | refl => exact ⟨[i], rfl, rfl, fun _ hm => by simp at hm⟩
        | @tail b c _ hbc ih =>
          obtain ⟨l, hh, hl, hst⟩ := ih
          refine ⟨l ++ [c], ?_, by simp, ?_⟩
          · cases l with | nil => simp at hh | cons x xs => simpa using hh
          · intro m hm
            rw [List.length_append, List.length_singleton] at hm
            by_cases hlt : m + 1 < l.length
            · simp only [List.getElem_append_left (by omega : m < l.length),
                List.getElem_append_left hlt]
              exact hst m hlt
            · have hm_eq : m = l.length - 1 := by omega
              have hlne : l ≠ [] := by intro h0; rw [h0] at hh; simp at hh
              have hlb : l[m]'(by omega) = b := by
                have hg : l.getLast? = l[l.length - 1]? := List.getLast?_eq_getElem?
                rw [hl, List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)] at hg
                simpa [hm_eq] using (Option.some.inj hg).symm
              simp only [List.getElem_append_left (by omega : m < l.length),
                List.getElem_append_right (by omega : l.length ≤ m + 1),
                show m + 1 - l.length = 0 by omega, List.getElem_cons_zero, hlb]
              exact hbc
      let P : ℕ → Prop := fun len => ∃ l : List (Fin n), l.length = len ∧
        l.head? = some i ∧ l.getLast? = some j ∧
        ∀ m (hm : m + 1 < l.length), adj l[m] l[m + 1]
      have hP : ∃ len, P len := by obtain ⟨l, h1, h2, h3⟩ := hpath; exact ⟨l.length, l, rfl, h1, h2, h3⟩
      let minLen := Nat.find hP
      obtain ⟨l, hlen, hh, hl, hst⟩ := Nat.find_spec hP
      refine ⟨l, ?_, hh, hl, hst⟩
      by_contra hnot
      rw [List.nodup_iff_injective_getElem] at hnot
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, heq, hne⟩ := hnot
      have hne_nat : a ≠ b := fun h => hne (Fin.ext h)
      dsimp at heq
      wlog hab : a < b generalizing a b
      · exact this b hb a ha heq.symm (Ne.symm hne) (Ne.symm hne_nat) (by omega)
      · let l' := l.take a ++ l.drop b
        have hl'_len : l'.length < minLen := by
          dsimp [l']; rw [List.length_append, List.length_take, List.length_drop]; omega
        have hl'_head : l'.head? = some i := by
          by_cases ha0 : a = 0
          · subst ha0
            have h0 : l[0]'(by omega) = i := by
              cases l with | nil => simp at hh | cons x xs => simpa using hh
            have hdrop : (l.drop b).head? = some l[b] := by
              rw [List.head?_drop, List.getElem?_eq_getElem hb]
            simpa [l', hdrop, ← heq] using h0
          · have htake : (l.take a).head? = l.head? := by
              cases l with | nil => simp at hh | cons x xs => cases a with | zero => omega | succ a' => simp
            have hne_take : l.take a ≠ [] := by
              intro h0
              have hlen0 := congrArg List.length h0
              rw [List.length_take, List.length_nil, min_eq_left ha.le] at hlen0
              omega
            rw [List.head?_append_of_ne_nil _ hne_take, htake, hh]
        have hl'_last : l'.getLast? = some j := by
          have hne_drop : l.drop b ≠ [] := by
            intro h0
            have hlen0 := congrArg List.length h0
            rw [List.length_drop, List.length_nil] at hlen0
            omega
          rw [List.getLast?_append_of_ne_nil _ hne_drop]
          rw [List.getLast?_eq_getElem?] at hl
          rw [List.getLast?_eq_getElem?]
          rw [List.length_drop, List.getElem?_drop, show b + (l.length - b - 1) = l.length - 1 by omega]
          exact hl
        have hl'_step : ∀ m (hm : m + 1 < l'.length), adj l'[m] l'[m + 1] := by
          intro m hm
          have hlen_t : (l.take a).length = a := by rw [List.length_take, min_eq_left (by omega)]
          by_cases hm1 : m + 1 < a
          · simp only [l', List.getElem_append_left (by omega : m < (l.take a).length),
              List.getElem_append_left (by omega : m + 1 < (l.take a).length), List.getElem_take]
            exact hst m (by omega)
          · by_cases hm2 : m < a
            · have hma : m + 1 = a := by omega
              simp only [l', List.getElem_append_left (by omega : m < (l.take a).length),
                List.getElem_append_right (by omega : (l.take a).length ≤ m + 1),
                List.getElem_take, hlen_t, show m + 1 - a = 0 by omega, List.getElem_drop, add_zero, ← heq]
              simpa [hma] using hst m (by omega)
            · simp only [l', List.getElem_append_right (by omega : (l.take a).length ≤ m),
                List.getElem_append_right (by omega : (l.take a).length ≤ m + 1),
                hlen_t, List.getElem_drop]
              have hidx : b + (m + 1 - a) = (b + (m - a)) + 1 := by omega
              simp only [hidx]
              exact hst (b + (m - a)) (by
                rw [List.length_append, hlen_t, List.length_drop] at hm; omega)
        exact Nat.find_min hP hl'_len ⟨l', rfl, hl'_head, hl'_last, hl'_step⟩
    obtain ⟨l, hnodup, hh, hl, hst⟩ := hex
    have hlen_le : l.length ≤ n := by
      have h1 : l.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin] at h1
      exact h1
    have htri : ∀ (k : ℕ) (hk : k < l.length),
        ‖lam (l[0]'(by omega)) - lam (l[k]'hk)‖ ≤ (k : ℝ) * r := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep := hst k hk
        have hsp : lam (l[0]'(by omega)) - lam (l[k + 1]'hk) =
            (lam (l[0]'(by omega)) - lam (l[k]'(by omega))) +
              (lam (l[k]'(by omega)) - lam (l[k + 1]'hk)) := by ring
        rw [hsp]
        have h1 := (norm_add_le _ _).trans (add_le_add (ih (by omega)) hstep)
        push_cast; linarith
    have hlne : l ≠ [] := by intro h0; rw [h0] at hh; simp at hh
    have hlpos : 0 < l.length := List.length_pos_of_ne_nil hlne
    have h0 : l[0]'hlpos = i := by
      cases l with | nil => exact absurd rfl hlne | cons x xs => simpa using hh
    have hlast : l[l.length - 1]'(Nat.sub_lt hlpos Nat.one_pos) = j := by
      have hg : l.getLast? = l[l.length - 1]? := List.getLast?_eq_getElem?
      rw [hl, List.getElem?_eq_getElem (Nat.sub_lt hlpos Nat.one_pos)] at hg
      exact (Option.some.inj hg).symm
    have hbound := htri (l.length - 1) (Nat.sub_lt hlpos Nat.one_pos)
    rw [h0, hlast] at hbound
    have hle : ((l.length - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : l.length - 1 ≤ n - 1)
    exact hbound.trans (mul_le_mul_of_nonneg_right hle hr)
  let cls : Fin n → Fin n := fun i =>
    (Finset.univ.filter (fun k : Fin n => eqv i k)).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  have hcls_eqv : ∀ i, eqv i (cls i) := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hcls_set : ∀ i j, eqv i j →
      Finset.univ.filter (fun k : Fin n => eqv i k) =
      Finset.univ.filter (fun k : Fin n => eqv j k) := by
    intro i j hij
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik => Relation.ReflTransGen.trans (heqv_symm hij) hik,
           fun hjk => Relation.ReflTransGen.trans hij hjk⟩
  have hmin_congr : ∀ {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → s.min' hs = t.min' ht := by rintro s _ hs ht rfl; rfl
  refine ⟨cls, ?_, ?_, ?_⟩
  · intro i
    exact hmin_congr _ _ (hcls_set i (cls i) (hcls_eqv i)).symm
  · intro i j heq
    have hi : eqv i (cls i) := hcls_eqv i
    have hj : eqv j (cls j) := hcls_eqv j
    rw [heq] at hi
    exact hdist i j (Relation.ReflTransGen.trans hi (heqv_symm hj))
  · intro i j hne
    by_contra hle
    push Not at hle
    have hij : eqv i j := Relation.ReflTransGen.single hle
    have hset := hcls_set i j hij
    apply hne
    dsimp [cls]
    simp_rw [hset]

def approxConst : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, n => max (8 * Real.sqrt (n : ℝ))
      (max (Real.sqrt (n : ℝ) * (n : ℝ)) (3 * Real.sqrt (n : ℝ) * approxConst k n + 2))

theorem approxConst_nonneg : ∀ k n, 0 ≤ approxConst k n
  | 0, _ => le_rfl
  | _ + 1, n => le_trans (by positivity) (le_max_left _ _)

theorem approxConst_mono : ∀ k {m n}, m ≤ n → approxConst k m ≤ approxConst k n
  | 0, _, _, _ => le_rfl
  | k + 1, m, n, hmn => by
    have hmr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hmr
    have hih := approxConst_mono k hmn
    dsimp [approxConst]
    refine max_le (le_trans (by linarith) (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    · exact mul_le_mul hsq hmr (Nat.cast_nonneg m) (Real.sqrt_nonneg _)
    · have h1 := mul_le_mul hsq hih (approxConst_nonneg k m) (Real.sqrt_nonneg _)
      linarith

theorem almost_commuting_unitary_approx (k : ℕ) :
    ∀ (n : ℕ) (U : Fin k → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ),
      0 ≤ δ →
      (∀ a b : Fin k, ‖(U a).val * (U b).val - (U b).val * (U a).val‖ ≤ δ) →
      ∃ V : Fin k → Matrix.unitaryGroup (Fin n) ℂ,
        (∀ a b : Fin k, (V a).val * (V b).val = (V b).val * (V a).val) ∧
        (∀ a : Fin k, ‖(V a).val - (U a).val‖ ≤ approxConst k n * Real.sqrt δ) := by
  induction k with
  | zero =>
    intro n U δ _ _
    exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro n U δ hδ0 hcomm
    by_cases hδ_zero : δ = 0
    · subst hδ_zero
      refine ⟨U, ?_, ?_⟩
      · intro a b
        have h0 := hcomm a b
        have hle : ‖(U a).val * (U b).val - (U b).val * (U a).val‖ = 0 :=
          le_antisymm h0 (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp hle)
      · intro a
        simp
    by_cases hδ_large : 1 / 16 ≤ δ
    · refine ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
      intro a
      have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (U a).val‖ ≤
          ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ + ‖(U a).val‖ := norm_sub_le _ _
      have h2 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = Real.sqrt (n : ℝ) := by
        simpa using frob_unitary_norm (1 : Matrix.unitaryGroup (Fin n) ℂ)
      have h3 : ‖(U a).val‖ = Real.sqrt (n : ℝ) := frob_unitary_norm (U a)
      have hsq : (1 / 4 : ℝ) ≤ Real.sqrt δ := by
        rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hδ_large
      have hC : 8 * Real.sqrt (n : ℝ) ≤ approxConst (k + 1) n := le_max_left _ _
      calc
        ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (U a).val‖ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
        _ = (8 * Real.sqrt (n : ℝ)) * (1 / 4) := by ring
        _ ≤ (8 * Real.sqrt (n : ℝ)) * Real.sqrt δ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ approxConst (k + 1) n * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
    have hδ_lt : δ < 1 / 16 := not_le.mp hδ_large
    have hr_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    let r : ℝ := Real.sqrt δ
    have hr_sq : r ^ 2 = δ := Real.sq_sqrt hδ0
    obtain ⟨Q, lam, hlam1, hU0⟩ := unitary_diagonalize (U 0)
    have hQ1 : Q.val * Q.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Q.property
    have hQ2 : Q.valᴴ * Q.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.property
    let Qinv : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨Q.valᴴ, Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hQ2)⟩
    let W : Fin (k + 1) → Matrix.unitaryGroup (Fin n) ℂ := fun a => Qinv * U a * Q
    have hW_val (a : Fin (k + 1)) : (W a).val = Q.valᴴ * (U a).val * Q.val := rfl
    have hW0 : (W 0).val = Matrix.diagonal lam := by
      rw [hW_val 0, hU0]
      simp only [mul_assoc]
      rw [← mul_assoc Q.valᴴ Q.val, hQ2, one_mul, mul_one]
    have hW_comm (a b : Fin (k + 1)) :
        ‖(W a).val * (W b).val - (W b).val * (W a).val‖ ≤ δ := by
      have hrew : (W a).val * (W b).val - (W b).val * (W a).val =
          Qinv.val * ((U a).val * (U b).val - (U b).val * (U a).val) * Q.val := by
        simp only [hW_val, Qinv, mul_sub, sub_mul, mul_assoc]
        congr 1
        · congr 1; rw [← mul_assoc Q.val Q.valᴴ, hQ1, one_mul]
        · congr 1; rw [← mul_assoc Q.val Q.valᴴ, hQ1, one_mul]
      rw [hrew, frob_unitary_mul_right, frob_unitary_mul_left]
      exact hcomm a b
    obtain ⟨cls, hcls_idem, hcls_in, hcls_out⟩ := eigenvalue_cluster_partition lam hr_pos.le
    let lam' : Fin n → ℂ := fun i => lam (cls i)
    have hlam'1 (i : Fin n) : ‖lam' i‖ = 1 := hlam1 (cls i)
    let D0 : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨Matrix.diagonal lam', Matrix.mem_unitaryGroup_iff.mpr (by
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        have hd : (fun i : Fin n => lam' i * star lam' i) = fun _ => (1 : ℂ) := by
          funext i
          rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', hlam'1 i]
          simp
        rw [hd, Matrix.diagonal_one])⟩
    have hD0_dist : ‖D0.val - (W 0).val‖ ≤ Real.sqrt (n : ℝ) * (n : ℝ) * r := by
      have hsq : ‖D0.val - (W 0).val‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * (n : ℝ) * r) ^ 2 := by
        rw [hW0]
        change ‖Matrix.diagonal lam' - Matrix.diagonal lam‖ ^ 2 ≤ _
        rw [Matrix.diagonal_sub, frob_sq_eq]
        have hdiag : ∑ i : Fin n, ∑ j : Fin n,
            ‖(Matrix.diagonal (fun k => lam' k - lam k)) i j‖ ^ 2 = ∑ i : Fin n, ‖lam (cls i) - lam i‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single i]
          · simp [Matrix.diagonal, lam']
          · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hdiag]
        have hterm (i : Fin n) : ‖lam (cls i) - lam i‖ ^ 2 ≤ ((n : ℝ) * r) ^ 2 := by
          have h1 := hcls_in (cls i) i (hcls_idem i)
          have h2 : ((n - 1 : ℕ) : ℝ) * r ≤ (n : ℝ) * r := by
            gcongr; exact_mod_cast Nat.sub_le n 1
          exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
        calc
          ∑ i : Fin n, ‖lam (cls i) - lam i‖ ^ 2
              ≤ ∑ _ : Fin n, ((n : ℝ) * r) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (n : ℝ) * ((n : ℝ) * r) ^ 2 := by simp
          _ = (Real.sqrt (n : ℝ) * (n : ℝ) * r) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      nlinarith [norm_nonneg (D0.val - (W 0).val),
        show 0 ≤ Real.sqrt (n : ℝ) * (n : ℝ) * r by positivity]
    let M : Fin k → Matrix (Fin n) (Fin n) ℂ := fun b => (W b.succ).val
    let A : Fin k → Matrix (Fin n) (Fin n) ℂ := fun b i j => if cls i = cls j then M b i j else 0
    let B : Fin k → Matrix (Fin n) (Fin n) ℂ := fun b i j => if cls i = cls j then 0 else M b i j
    have hM_eq (b : Fin k) : M b = A b + B b := by
      ext i j; dsimp [A, B]; split_ifs <;> simp
    have hB_norm (b : Fin k) : ‖B b‖ ≤ r := by
      have hsq : r ^ 2 * ‖B b‖ ^ 2 ≤ r ^ 4 := by
        rw [frob_sq_eq, Finset.mul_sum]
        have hsum_le : ∑ i : Fin n, r ^ 2 * ∑ j : Fin n, ‖B b i j‖ ^ 2 ≤
            ‖(W 0).val * M b - M b * (W 0).val‖ ^ 2 := by
          rw [frob_sq_eq]
          apply Finset.sum_le_sum; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          have hcomm_ij : ((W 0).val * M b - M b * (W 0).val) i j = (lam i - lam j) * M b i j := by
            rw [hW0, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
          rw [hcomm_ij, norm_mul, mul_pow]
          dsimp [B]
          split_ifs with h
          · simp; positivity
          · have hgt : r < ‖lam i - lam j‖ := hcls_out i j h
            have hsq_le : r ^ 2 ≤ ‖lam i - lam j‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hgt.le 2
            exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
        have hcomm_b : ‖(W 0).val * M b - M b * (W 0).val‖ ^ 2 ≤ r ^ 4 := by
          have h1 := hW_comm 0 b.succ
          have h2 : ‖(W 0).val * M b - M b * (W 0).val‖ ^ 2 ≤ δ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          rwa [← hr_sq, show (r ^ 2) ^ 2 = r ^ 4 by ring] at h2
        exact hsum_le.trans hcomm_b
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hB2 : ‖B b‖ ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith [norm_nonneg (B b)]
    have hAB_diag (a b : Fin k) (i j : Fin n) (hij : cls i = cls j) :
        (A a * B b) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro m _
      dsimp [A, B]
      by_cases hm : cls i = cls m
      · have hmj : cls m = cls j := hm.symm.trans hij
        simp only [hm, hmj, ↓reduceIte, mul_zero]
      · simp only [hm, ↓reduceIte, zero_mul]
    have hBA_diag (a b : Fin k) (i j : Fin n) (hij : cls i = cls j) :
        (B a * A b) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro m _
      dsimp [A, B]
      by_cases hm : cls m = cls j
      · have him : cls i = cls m := hij.trans hm.symm
        simp only [him, ↓reduceIte, zero_mul]
      · simp only [hm, ↓reduceIte, mul_zero]
    have hAhB_diag (b : Fin k) (i j : Fin n) (hij : cls i = cls j) :
        ((A b)ᴴ * B b) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro m _
      simp only [Matrix.conjTranspose_apply, A, B]
      by_cases hm : cls m = cls i
      · simp only [hm, hij, ↓reduceIte, mul_zero]
      · simp only [hm, ↓reduceIte, star_zero, zero_mul]
    have hBhA_diag (b : Fin k) (i j : Fin n) (hij : cls i = cls j) :
        ((B b)ᴴ * A b) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro m _
      simp only [Matrix.conjTranspose_apply, A, B]
      by_cases hm : cls m = cls j
      · have hmi : cls m = cls i := hm.trans hij.symm
        simp only [hmi, ↓reduceIte, star_zero, zero_mul]
      · simp only [hm, ↓reduceIte, mul_zero]
    have hA_unit_err (b : Fin k) : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b‖ ≤ δ := by
      have hentry (i j : Fin n) :
          ((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) i j =
          if cls i = cls j then ((B b)ᴴ * B b) i j else 0 := by
        by_cases hij : cls i = cls j
        · simp only [hij, ↓reduceIte]
          have hMM : (M b)ᴴ * M b = 1 := Matrix.mem_unitaryGroup_iff'.mp (W b.succ).property
          have hexp : (1 : Matrix (Fin n) (Fin n) ℂ) =
              (A b)ᴴ * A b + (B b)ᴴ * B b + (A b)ᴴ * B b + (B b)ᴴ * A b := by
            rw [← hMM, hM_eq b, Matrix.conjTranspose_add, add_mul, mul_add, mul_add]; abel
          have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) hexp
          simp only [Matrix.add_apply, hAhB_diag b i j hij, hBhA_diag b i j hij, add_zero] at h1
          rw [Matrix.sub_apply, h1]; ring
        · simp only [hij, ↓reduceIte, Matrix.sub_apply]
          have h10 : (1 : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
            rw [Matrix.one_apply_ne]; intro heq; exact hij (congrArg cls heq)
          have hAA0 : ((A b)ᴴ * A b) i j = 0 := by
            rw [Matrix.mul_apply]
            apply Finset.sum_eq_zero; intro m _
            simp only [Matrix.conjTranspose_apply, A]
            by_cases hm : cls m = cls i
            · have hne : cls m ≠ cls j := hm.trans_ne hij
              simp only [hne, ↓reduceIte, mul_zero]
            · simp only [hm, ↓reduceIte, star_zero, zero_mul]
          rw [h10, hAA0, sub_zero]
      have hsq : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b‖ ^ 2 ≤ ‖(B b)ᴴ * B b‖ ^ 2 := by
        rw [frob_sq_eq, frob_sq_eq]
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [hentry i j]
        split_ifs
        · exact le_rfl
        · simp
      have hBB : ‖(B b)ᴴ * B b‖ ≤ δ := by
        calc
          ‖(B b)ᴴ * B b‖ ≤ ‖(B b)ᴴ‖ * ‖B b‖ := frob_mul_le _ _
          _ = ‖B b‖ * ‖B b‖ := by rw [Matrix.frobenius_norm_conjTranspose]
          _ ≤ r * r := mul_le_mul (hB_norm b) (hB_norm b) (norm_nonneg _) hr_pos.le
          _ = δ := by rw [← sq, hr_sq]
      have hle : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b‖ ≤ ‖(B b)ᴴ * B b‖ := by
        nlinarith [norm_nonneg ((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b),
          norm_nonneg ((B b)ᴴ * B b)]
      exact hle.trans hBB
    let sz : Fin n → ℕ := fun c => Fintype.card {i : Fin n // cls i = c}
    let eqvC : ∀ c : Fin n, Fin (sz c) ≃ {i : Fin n // cls i = c} :=
      fun c => (Fintype.equivFin {i : Fin n // cls i = c}).symm
    let Ac : ∀ (c : Fin n) (b : Fin k), Matrix (Fin (sz c)) (Fin (sz c)) ℂ :=
      fun c b p q => A b (eqvC c p).1 (eqvC c q).1
    have hsum_sub : ∀ {β : Type} [AddCommMonoid β] (c : Fin n) (f : Fin n → β),
        (∑ m : {i : Fin n // cls i = c}, f m.1) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin n => cls m = c), f m := by
      intro β _ c f
      exact (Finset.sum_subtype (Finset.univ.filter fun m : Fin n => cls m = c)
        (p := fun m : Fin n => cls m = c) (fun _ => by simp) f).symm
    have hAc_mul (c : Fin n) (X Y : Matrix (Fin n) (Fin n) ℂ)
        (hX : ∀ i j, cls i ≠ cls j → X i j = 0) :
        ∀ p q : Fin (sz c),
          ((Matrix.of fun p' q' => X (eqvC c p').1 (eqvC c q').1) *
           (Matrix.of fun p' q' => Y (eqvC c p').1 (eqvC c q').1)) p q =
          (X * Y) (eqvC c p).1 (eqvC c q).1 := by
      intro p q
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hsub : ∑ m : Fin (sz c), X (eqvC c p).1 (eqvC c m).1 * Y (eqvC c m).1 (eqvC c q).1 =
          ∑ m : {i : Fin n // cls i = c}, X (eqvC c p).1 m.1 * Y m.1 (eqvC c q).1 :=
        Fintype.sum_equiv (eqvC c) _ _ (fun _ => rfl)
      rw [hsub, hsum_sub c (fun m => X (eqvC c p).1 m * Y m (eqvC c q).1)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m _ hm
      have hne : cls (eqvC c p).1 ≠ cls m := by
        rw [(eqvC c p).2]; exact Ne.symm (by simpa using hm)
      rw [hX _ _ hne, zero_mul]
    have hAc_err (c : Fin n) (b : Fin k) :
        ‖(1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b‖ ≤ δ := by
      have hentry (p q : Fin (sz c)) :
          ((1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b) p q =
          ((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) (eqvC c p).1 (eqvC c q).1 := by
        have hmul := hAc_mul c (A b)ᴴ (A b) (fun i j hij => by
          have hne : cls j ≠ cls i := Ne.symm hij
          simp only [Matrix.conjTranspose_apply, A, hne, ↓reduceIte, star_zero]) p q
        have h1 : ((1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) p q) =
            ((1 : Matrix (Fin n) (Fin n) ℂ) (eqvC c p).1 (eqvC c q).1) := by
          by_cases hpq : p = q
          · subst hpq; simp
          · have hne : (eqvC c p).1 ≠ (eqvC c q).1 := fun h =>
              hpq ((eqvC c).injective (Subtype.ext h))
            simp [Matrix.one_apply_ne hpq, Matrix.one_apply_ne hne]
        rw [Matrix.sub_apply, Matrix.sub_apply, h1]
        have h2 : ((Ac c b)ᴴ * Ac c b) p q = ((A b)ᴴ * A b) (eqvC c p).1 (eqvC c q).1 := by
          change ((Matrix.of fun p' q' => (A b)ᴴ (eqvC c p').1 (eqvC c q').1) *
            (Matrix.of fun p' q' => A b (eqvC c p').1 (eqvC c q').1)) p q = _
          exact hmul
        rw [h2]
      have hsq : ‖(1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b‖ ^ 2 ≤
          ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b‖ ^ 2 := by
        rw [frob_sq_eq, frob_sq_eq]
        have h1 : ∑ p : Fin (sz c), ∑ q : Fin (sz c),
            ‖((1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b) p q‖ ^ 2 =
            ∑ p : {i : Fin n // cls i = c}, ∑ q : {i : Fin n // cls i = c},
              ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) p.1 q.1‖ ^ 2 := by
          simp_rw [hentry]
          exact Fintype.sum_equiv (eqvC c) _ _ fun p => Fintype.sum_equiv (eqvC c) _ _ fun _ => rfl
        rw [h1]
        have h2 : ∑ p : {i : Fin n // cls i = c}, ∑ q : {i : Fin n // cls i = c},
            ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) p.1 q.1‖ ^ 2 =
            ∑ i ∈ Finset.univ.filter (fun m : Fin n => cls m = c),
              ∑ j ∈ Finset.univ.filter (fun m : Fin n => cls m = c),
                ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) i j‖ ^ 2 := by
          rw [hsum_sub c (fun i => ∑ q : {m : Fin n // cls m = c},
            ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) i q.1‖ ^ 2)]
          apply Finset.sum_congr rfl; intro i _
          exact hsum_sub c (fun j => ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b) i j‖ ^ 2)
        rw [h2]
        refine (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hle : ‖(1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b‖ ≤
          ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b‖ := by
        nlinarith [norm_nonneg ((1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b),
          norm_nonneg ((1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b)]
      exact hle.trans (hA_unit_err b)
    have hpolar (c : Fin n) (b : Fin k) :
        ∃ Wc : Matrix.unitaryGroup (Fin (sz c)) ℂ,
          ‖Wc.val - Ac c b‖ ≤ ‖(1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b‖ :=
      frob_polar_correction (Ac c b) _ (norm_nonneg _)
        ((hAc_err c b).trans (by linarith)) le_rfl
    choose Wc hWc_dist using hpolar
    have hWc_comm (c : Fin n) (a b : Fin k) :
        ‖(Wc c a).val * (Wc c b).val - (Wc c b).val * (Wc c a).val‖ ≤ 9 * δ := by
      have hAc_comm : ‖Ac c a * Ac c b - Ac c b * Ac c a‖ ≤ 3 * δ := by
        have hentry (p q : Fin (sz c)) :
            (Ac c a * Ac c b - Ac c b * Ac c a) p q =
            ((M a * M b - M b * M a) - B a * B b + B b * B a) (eqvC c p).1 (eqvC c q).1 := by
          have hm1 := hAc_mul c (A a) (A b) (fun i j hij => by simp [A, hij]) p q
          have hm2 := hAc_mul c (A b) (A a) (fun i j hij => by simp [A, hij]) p q
          have hij : cls (eqvC c p).1 = cls (eqvC c q).1 := (eqvC c p).2.trans (eqvC c q).2.symm
          have hMM1 : (M a * M b) (eqvC c p).1 (eqvC c q).1 =
              (A a * A b) (eqvC c p).1 (eqvC c q).1 + (B a * B b) (eqvC c p).1 (eqvC c q).1 := by
            rw [hM_eq a, hM_eq b, add_mul, mul_add, mul_add]
            simp only [Matrix.add_apply, hAB_diag a b _ _ hij, hBA_diag a b _ _ hij, add_zero, zero_add]
          have hMM2 : (M b * M a) (eqvC c p).1 (eqvC c q).1 =
              (A b * A a) (eqvC c p).1 (eqvC c q).1 + (B b * B a) (eqvC c p).1 (eqvC c q).1 := by
            rw [hM_eq b, hM_eq a, add_mul, mul_add, mul_add]
            simp only [Matrix.add_apply, hAB_diag b a _ _ hij, hBA_diag b a _ _ hij, add_zero, zero_add]
          rw [Matrix.sub_apply]
          have hma : (Ac c a * Ac c b) p q = (A a * A b) (eqvC c p).1 (eqvC c q).1 := hm1
          have hmb : (Ac c b * Ac c a) p q = (A b * A a) (eqvC c p).1 (eqvC c q).1 := hm2
          rw [hma, hmb]
          simp only [Matrix.add_apply, Matrix.sub_apply, hMM1, hMM2]
          ring
        have hsq : ‖Ac c a * Ac c b - Ac c b * Ac c a‖ ^ 2 ≤
            ‖(M a * M b - M b * M a) - B a * B b + B b * B a‖ ^ 2 := by
          rw [frob_sq_eq, frob_sq_eq]
          simp_rw [hentry]
          have h1a : ∑ p : Fin (sz c), ∑ q : Fin (sz c),
              ‖((M a * M b - M b * M a) - B a * B b + B b * B a) (eqvC c p).1 (eqvC c q).1‖ ^ 2 =
              ∑ p : {i : Fin n // cls i = c}, ∑ q : {i : Fin n // cls i = c},
                ‖((M a * M b - M b * M a) - B a * B b + B b * B a) p.1 q.1‖ ^ 2 :=
            Fintype.sum_equiv (eqvC c) _ _ fun p => Fintype.sum_equiv (eqvC c) _ _ fun _ => rfl
          have h1 : ∑ p : Fin (sz c), ∑ q : Fin (sz c),
              ‖((M a * M b - M b * M a) - B a * B b + B b * B a) (eqvC c p).1 (eqvC c q).1‖ ^ 2 =
              ∑ i ∈ Finset.univ.filter (fun m : Fin n => cls m = c),
                ∑ j ∈ Finset.univ.filter (fun m : Fin n => cls m = c),
                  ‖((M a * M b - M b * M a) - B a * B b + B b * B a) i j‖ ^ 2 := by
            rw [h1a, hsum_sub c (fun i => ∑ q : {m : Fin n // cls m = c},
              ‖((M a * M b - M b * M a) - B a * B b + B b * B a) i q.1‖ ^ 2)]
            apply Finset.sum_congr rfl; intro i _
            exact hsum_sub c (fun j => ‖((M a * M b - M b * M a) - B a * B b + B b * B a) i j‖ ^ 2)
          rw [h1]
          refine (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hle : ‖Ac c a * Ac c b - Ac c b * Ac c a‖ ≤
            ‖(M a * M b - M b * M a) - B a * B b + B b * B a‖ := by
          nlinarith [norm_nonneg (Ac c a * Ac c b - Ac c b * Ac c a),
            norm_nonneg ((M a * M b - M b * M a) - B a * B b + B b * B a)]
        have htri : ‖(M a * M b - M b * M a) - B a * B b + B b * B a‖ ≤
            ‖M a * M b - M b * M a‖ + ‖B a * B b‖ + ‖B b * B a‖ := by
          linarith [norm_add_le ((M a * M b - M b * M a) - B a * B b) (B b * B a),
            norm_sub_le (M a * M b - M b * M a) (B a * B b)]
        have hB1 : ‖B a * B b‖ ≤ δ :=
          (frob_mul_le _ _).trans ((mul_le_mul (hB_norm a) (hB_norm b) (norm_nonneg _) hr_pos.le).trans
            (by rw [← sq, hr_sq]))
        have hB2 : ‖B b * B a‖ ≤ δ :=
          (frob_mul_le _ _).trans ((mul_le_mul (hB_norm b) (hB_norm a) (norm_nonneg _) hr_pos.le).trans
            (by rw [← sq, hr_sq]))
        have hMc : ‖M a * M b - M b * M a‖ ≤ δ := hW_comm a.succ b.succ
        linarith
      have hprod_err (x y : Fin k) :
          ‖(Wc c x).val * (Wc c y).val - Ac c x * Ac c y‖ ≤ 3 * δ := by
        have hident : (Wc c x).val * (Wc c y).val - Ac c x * Ac c y =
            ((Wc c x).val - Ac c x) * (Wc c y).val + (Wc c x).val * ((Wc c y).val - Ac c y) -
              ((Wc c x).val - Ac c x) * ((Wc c y).val - Ac c y) := by
          simp only [sub_mul, mul_sub]; abel
        rw [hident]
        have hx : ‖(Wc c x).val - Ac c x‖ ≤ δ := (hWc_dist c x).trans (hAc_err c x)
        have hy : ‖(Wc c y).val - Ac c y‖ ≤ δ := (hWc_dist c y).trans (hAc_err c y)
        have h1 : ‖((Wc c x).val - Ac c x) * (Wc c y).val‖ ≤ δ := by
          rw [frob_unitary_mul_right]; exact hx
        have h2 : ‖(Wc c x).val * ((Wc c y).val - Ac c y)‖ ≤ δ := by
          rw [frob_unitary_mul_left]; exact hy
        have h3 : ‖((Wc c x).val - Ac c x) * ((Wc c y).val - Ac c y)‖ ≤ δ := by
          calc
            _ ≤ ‖(Wc c x).val - Ac c x‖ * ‖(Wc c y).val - Ac c y‖ := frob_mul_le _ _
            _ ≤ δ * δ := mul_le_mul hx hy (norm_nonneg _) hδ0
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ0
            _ = δ := mul_one δ
        linarith [norm_sub_le (((Wc c x).val - Ac c x) * (Wc c y).val + (Wc c x).val * ((Wc c y).val - Ac c y))
          (((Wc c x).val - Ac c x) * ((Wc c y).val - Ac c y)),
          norm_add_le (((Wc c x).val - Ac c x) * (Wc c y).val) ((Wc c x).val * ((Wc c y).val - Ac c y))]
      have hsp : (Wc c a).val * (Wc c b).val - (Wc c b).val * (Wc c a).val =
          ((Wc c a).val * (Wc c b).val - Ac c a * Ac c b) +
          (Ac c a * Ac c b - Ac c b * Ac c a) -
          ((Wc c b).val * (Wc c a).val - Ac c b * Ac c a) := by abel
      rw [hsp]
      linarith [hprod_err a b, hprod_err b a, hAc_comm,
        norm_sub_le (((Wc c a).val * (Wc c b).val - Ac c a * Ac c b) + (Ac c a * Ac c b - Ac c b * Ac c a))
          ((Wc c b).val * (Wc c a).val - Ac c b * Ac c a),
        norm_add_le ((Wc c a).val * (Wc c b).val - Ac c a * Ac c b) (Ac c a * Ac c b - Ac c b * Ac c a)]
    have hIH (c : Fin n) :
        ∃ Yc : Fin k → Matrix.unitaryGroup (Fin (sz c)) ℂ,
          (∀ a b : Fin k, (Yc a).val * (Yc b).val = (Yc b).val * (Yc a).val) ∧
          (∀ b : Fin k, ‖(Yc b).val - (Wc c b).val‖ ≤ approxConst k (sz c) * Real.sqrt (9 * δ)) :=
      ih (sz c) (Wc c) (9 * δ) (by positivity) (hWc_comm c)
    choose Yc hYc_comm hYc_dist using hIH
    let toIdx (i : Fin n) : Fin (sz (cls i)) := (eqvC (cls i)).symm ⟨i, rfl⟩
    let blockAssemble (F : ∀ c : Fin n, Matrix (Fin (sz c)) (Fin (sz c)) ℂ) :
        Matrix (Fin n) (Fin n) ℂ :=
      fun i j => if h : cls i = cls j then
        F (cls i) (toIdx i) ((eqvC (cls i)).symm ⟨j, h.symm⟩)
      else 0
    have hba_mul (F G : ∀ c : Fin n, Matrix (Fin (sz c)) (Fin (sz c)) ℂ) :
        blockAssemble F * blockAssemble G = blockAssemble (fun c => F c * G c) := by
      ext i j
      rw [Matrix.mul_apply]
      dsimp [blockAssemble]
      by_cases hij : cls i = cls j
      · conv_rhs => simp only [hij, ↓reduceDIte]
        rw [Matrix.mul_apply]
        have hsub : ∑ m : Fin (sz (cls i)),
            F (cls i) (toIdx i) m * G (cls i) m ((eqvC (cls i)).symm ⟨j, hij.symm⟩) =
            ∑ m : {x : Fin n // cls x = cls i},
              F (cls i) (toIdx i) ((eqvC (cls i)).symm m) *
                G (cls i) ((eqvC (cls i)).symm m) ((eqvC (cls i)).symm ⟨j, hij.symm⟩) :=
          Fintype.sum_equiv (eqvC (cls i)) _ _ (fun p => by simp)
        rw [hsub]
        have hrhs : (∑ m : {x : Fin n // cls x = cls i},
            F (cls i) (toIdx i) ((eqvC (cls i)).symm m) *
              G (cls i) ((eqvC (cls i)).symm m) ((eqvC (cls i)).symm ⟨j, hij.symm⟩)) =
            ∑ x ∈ Finset.univ.filter (fun m : Fin n => cls m = cls i),
              (if h : cls i = cls x then F (cls i) (toIdx i) ((eqvC (cls i)).symm ⟨x, h.symm⟩) else 0) *
              (if h : cls x = cls j then G (cls x) (toIdx x) ((eqvC (cls x)).symm ⟨j, h.symm⟩) else 0) := by
          have hstep : ∀ x : {m : Fin n // cls m = cls i},
              F (cls i) (toIdx i) ((eqvC (cls i)).symm x) *
                G (cls i) ((eqvC (cls i)).symm x) ((eqvC (cls i)).symm ⟨j, hij.symm⟩) =
              (if h : cls i = cls x.1 then F (cls i) (toIdx i) ((eqvC (cls i)).symm ⟨x.1, h.symm⟩) else 0) *
              (if h : cls x.1 = cls j then G (cls x.1) (toIdx x.1) ((eqvC (cls x.1)).symm ⟨j, h.symm⟩) else 0) := by
            rintro ⟨x, hx⟩
            have h1 : cls i = cls x := hx.symm
            have h2 : cls x = cls j := hx.trans hij
            simp only [h1, h2, ↓reduceDIte]
            dsimp only [toIdx]
            have heq : ∀ (c1 c2 : Fin n) (hc : c1 = c2) (hx1 : cls x = c1) (hj1 : cls j = c1)
                (hx2 : cls x = c2) (hj2 : cls j = c2),
                G c1 ((eqvC c1).symm ⟨x, hx1⟩) ((eqvC c1).symm ⟨j, hj1⟩) =
                G c2 ((eqvC c2).symm ⟨x, hx2⟩) ((eqvC c2).symm ⟨j, hj2⟩) := by
              intro c1 c2 hc; subst hc; intros; rfl
            congr 1
            exact heq (cls i) (cls x) hx.symm hx hij.symm rfl h2.symm
          rw [Finset.sum_congr rfl fun x _ => hstep x]
          exact hsum_sub (cls i) (fun x =>
            (if h : cls i = cls x then F (cls i) (toIdx i) ((eqvC (cls i)).symm ⟨x, h.symm⟩) else 0) *
            (if h : cls x = cls j then G (cls x) (toIdx x) ((eqvC (cls x)).symm ⟨j, h.symm⟩) else 0))
        rw [hrhs]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hne : cls i ≠ cls x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp only [hne, ↓reduceDIte, zero_mul]
      · simp only [hij, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro m _
        by_cases him : cls i = cls m
        · have hne : cls m ≠ cls j := him.symm.trans_ne hij
          simp only [hne, ↓reduceDIte, mul_zero]
        · simp only [him, ↓reduceDIte, zero_mul]
    have hba_one : blockAssemble (fun c => (1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ)) = 1 := by
      ext i j
      dsimp [blockAssemble, toIdx]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hcls : cls i = cls j
        · simp only [hcls, ↓reduceDIte]
          rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne]
          intro heq
          have := (eqvC (cls i)).symm.injective heq
          exact hij (congrArg Subtype.val this)
        · simp only [hcls, ↓reduceDIte, Matrix.one_apply_ne hij]
    have hba_conj (F : ∀ c : Fin n, Matrix (Fin (sz c)) (Fin (sz c)) ℂ) :
        (blockAssemble F)ᴴ = blockAssemble (fun c => (F c)ᴴ) := by
      ext i j
      simp only [Matrix.conjTranspose_apply, blockAssemble, toIdx]
      by_cases hij : cls i = cls j
      · have hij' : cls j = cls i := hij.symm
        conv_lhs => simp only [hij', ↓reduceDIte]
        conv_rhs => simp only [hij, ↓reduceDIte]
        have hconj_eq : ∀ (c1 c2 : Fin n) (hc : c1 = c2)
            (hi1 : cls i = c1) (hj1 : cls j = c1) (hi2 : cls i = c2) (hj2 : cls j = c2),
            star (F c1 ((eqvC c1).symm ⟨j, hj1⟩) ((eqvC c1).symm ⟨i, hi1⟩)) =
            (F c2)ᴴ ((eqvC c2).symm ⟨i, hi2⟩) ((eqvC c2).symm ⟨j, hj2⟩) := by
          intro c1 c2 hc; subst hc; intros; rfl
        exact hconj_eq (cls j) (cls i) hij' hij rfl rfl hij'
      · have hij' : cls j ≠ cls i := Ne.symm hij
        simp only [hij', hij, ↓reduceDIte, star_zero]
    have hba_unit (F : ∀ c : Fin n, Matrix.unitaryGroup (Fin (sz c)) ℂ) :
        blockAssemble (fun c => (F c).val) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        hba_conj (fun c => (F c).val),
        hba_mul (fun c => (F c).val) (fun c => (F c).valᴴ)]
      have h1 : (fun c => (F c).val * (F c).valᴴ) = fun c => 1 := by
        funext c; exact Matrix.mem_unitaryGroup_iff.mp (F c).property
      rw [h1, hba_one]
    have hba_sub (F G : ∀ c : Fin n, Matrix (Fin (sz c)) (Fin (sz c)) ℂ) :
        blockAssemble F - blockAssemble G = blockAssemble (fun c => F c - G c) := by
      ext i j; dsimp [blockAssemble]; split_ifs <;> simp
    have hba_norm_sq (F : ∀ c : Fin n, Matrix (Fin (sz c)) (Fin (sz c)) ℂ) :
        ‖blockAssemble F‖ ^ 2 = ∑ c : Fin n, ‖F c‖ ^ 2 := by
      rw [frob_sq_eq]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, ‖blockAssemble F i j‖ ^ 2 =
          ∑ c : Fin n, ∑ i ∈ Finset.univ.filter (fun m : Fin n => cls m = c),
            ∑ j ∈ Finset.univ.filter (fun m : Fin n => cls m = c), ‖blockAssemble F i j‖ ^ 2 := by
        have hpart : ∀ (g : Fin n → ℝ), ∑ i : Fin n, g i =
            ∑ c : Fin n, ∑ i ∈ Finset.univ.filter (fun m : Fin n => cls m = c), g i := by
          intro g
          simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := cls) (f := g) (fun _ _ => Finset.mem_univ _)).symm
        rw [hpart]
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro i hi
        have hci : cls i = c := (Finset.mem_filter.mp hi).2
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        have hne : cls i ≠ cls j := by rw [hci]; intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
        simp [blockAssemble, hne]
      rw [h1]
      apply Finset.sum_congr rfl; intro c _
      rw [frob_sq_eq]
      have hsub1 : ∑ i ∈ Finset.univ.filter (fun m : Fin n => cls m = c),
          ∑ j ∈ Finset.univ.filter (fun m : Fin n => cls m = c), ‖blockAssemble F i j‖ ^ 2 =
          ∑ p : {m : Fin n // cls m = c}, ∑ q : {m : Fin n // cls m = c},
            ‖blockAssemble F p.1 q.1‖ ^ 2 := by
        rw [hsum_sub c (fun i => ∑ q : {m : Fin n // cls m = c}, ‖blockAssemble F i q.1‖ ^ 2)]
        apply Finset.sum_congr rfl; intro i _
        exact (hsum_sub c (fun j => ‖blockAssemble F i j‖ ^ 2)).symm
      rw [hsub1]
      symm
      have hba_eq : ∀ (c' : Fin n) (x y : Fin n) (hx : cls x = c') (hy : cls y = c'),
          blockAssemble F x y = F c' ((eqvC c').symm ⟨x, hx⟩) ((eqvC c').symm ⟨y, hy⟩) := by
        intro c' x y hx hy
        subst hx
        dsimp only [blockAssemble, toIdx]
        simp only [hy.symm, ↓reduceDIte]
      refine Fintype.sum_equiv (eqvC c) _ _ fun p =>
        Fintype.sum_equiv (eqvC c) _ _ fun q => ?_
      rw [hba_eq c (eqvC c p).1 (eqvC c q).1 (eqvC c p).2 (eqvC c q).2]
      have hsub_p : (⟨(eqvC c p).1, (eqvC c p).2⟩ : {m : Fin n // cls m = c}) = eqvC c p := rfl
      have hsub_q : (⟨(eqvC c q).1, (eqvC c q).2⟩ : {m : Fin n // cls m = c}) = eqvC c q := rfl
      rw [hsub_p, hsub_q, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hA_eq_ba (b : Fin k) : A b = blockAssemble (fun c => Ac c b) := by
      ext i j
      dsimp [A, blockAssemble, Ac, toIdx]
      by_cases hij : cls i = cls j
      · simp only [hij, ↓reduceIte, ↓reduceDIte, Equiv.apply_symm_apply]
      · simp only [hij, ↓reduceIte, ↓reduceDIte]
    let W' : Fin k → Matrix.unitaryGroup (Fin n) ℂ :=
      fun b => ⟨blockAssemble (fun c => (Wc c b).val), hba_unit (fun c => Wc c b)⟩
    let Y : Fin k → Matrix.unitaryGroup (Fin n) ℂ :=
      fun b => ⟨blockAssemble (fun c => (Yc c b).val), hba_unit (fun c => Yc c b)⟩
    have hW'_dist (b : Fin k) : ‖(W' b).val - A b‖ ≤ δ := by
      have hsq : ‖(W' b).val - A b‖ ^ 2 ≤ δ ^ 2 := by
        have hsub : (W' b).val - A b = blockAssemble (fun c => (Wc c b).val - Ac c b) := by
          rw [hA_eq_ba b]
          exact hba_sub (fun c => (Wc c b).val) (fun c => Ac c b)
        rw [hsub, hba_norm_sq (fun c => (Wc c b).val - Ac c b)]
        have hterm (c : Fin n) : ‖(Wc c b).val - Ac c b‖ ^ 2 ≤
            ‖(1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hWc_dist c b) 2
        have hba_err : (1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b =
            blockAssemble (fun c => (1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b) := by
          rw [hA_eq_ba b, hba_conj (fun c => Ac c b),
            hba_mul (fun c => (Ac c b)ᴴ) (fun c => Ac c b), ← hba_one,
            hba_sub (fun c => (1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ)) (fun c => (Ac c b)ᴴ * Ac c b)]
        calc
          ∑ c : Fin n, ‖(Wc c b).val - Ac c b‖ ^ 2
              ≤ ∑ c : Fin n, ‖(1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b‖ ^ 2 :=
            Finset.sum_le_sum fun c _ => hterm c
          _ = ‖(1 : Matrix (Fin n) (Fin n) ℂ) - (A b)ᴴ * A b‖ ^ 2 := by
            rw [hba_err,
              hba_norm_sq (fun c => (1 : Matrix (Fin (sz c)) (Fin (sz c)) ℂ) - (Ac c b)ᴴ * Ac c b)]
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA_unit_err b) 2
      nlinarith [norm_nonneg ((W' b).val - A b)]
    have hY_W'_dist (b : Fin k) : ‖(Y b).val - (W' b).val‖ ≤ 3 * Real.sqrt (n : ℝ) * approxConst k n * r := by
      have hsq : ‖(Y b).val - (W' b).val‖ ^ 2 ≤ (3 * Real.sqrt (n : ℝ) * approxConst k n * r) ^ 2 := by
        have hsub : (Y b).val - (W' b).val = blockAssemble (fun c => (Yc c b).val - (Wc c b).val) :=
          hba_sub (fun c => (Yc c b).val) (fun c => (Wc c b).val)
        rw [hsub, hba_norm_sq (fun c => (Yc c b).val - (Wc c b).val)]
        have hterm (c : Fin n) : ‖(Yc c b).val - (Wc c b).val‖ ^ 2 ≤ (3 * approxConst k n * r) ^ 2 := by
          have hsz : sz c ≤ n := by
            simpa [sz] using Fintype.card_subtype_le (fun i : Fin n => cls i = c)
          have hcm : approxConst k (sz c) ≤ approxConst k n := approxConst_mono k hsz
          have hsq9 : Real.sqrt (9 * δ) = 3 * r := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
              show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have h1 : ‖(Yc c b).val - (Wc c b).val‖ ≤ 3 * approxConst k n * r := by
            calc
              _ ≤ approxConst k (sz c) * Real.sqrt (9 * δ) := hYc_dist c b
              _ = 3 * approxConst k (sz c) * r := by rw [hsq9]; ring
              _ ≤ 3 * approxConst k n * r := by
                have := mul_le_mul_of_nonneg_right hcm hr_pos.le
                linarith
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc
          ∑ c : Fin n, ‖(Yc c b).val - (Wc c b).val‖ ^ 2
              ≤ ∑ _ : Fin n, (3 * approxConst k n * r) ^ 2 := Finset.sum_le_sum fun c _ => hterm c
          _ = (n : ℝ) * (3 * approxConst k n * r) ^ 2 := by simp
          _ = (3 * Real.sqrt (n : ℝ) * approxConst k n * r) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      nlinarith [norm_nonneg ((Y b).val - (W' b).val),
        show 0 ≤ 3 * Real.sqrt (n : ℝ) * approxConst k n * r by
          have := approxConst_nonneg k n; positivity]
    have hY_M_dist (b : Fin k) :
        ‖(Y b).val - M b‖ ≤ (3 * Real.sqrt (n : ℝ) * approxConst k n + 2) * r := by
      have hsp : (Y b).val - M b = ((Y b).val - (W' b).val) + ((W' b).val - A b) - B b := by
        rw [hM_eq b]; abel
      rw [hsp]
      have hδ_le_r : δ ≤ r := by
        have hr1 : r ≤ 1 := by
          have : r ^ 2 ≤ 1 ^ 2 := by linarith
          nlinarith
        nlinarith [hr_sq]
      linarith [hY_W'_dist b, hW'_dist b, hB_norm b,
        norm_sub_le (((Y b).val - (W' b).val) + ((W' b).val - A b)) (B b),
        norm_add_le ((Y b).val - (W' b).val) ((W' b).val - A b)]
    have hD0_Y_comm (b : Fin k) : D0.val * (Y b).val = (Y b).val * D0.val := by
      ext i j
      change (Matrix.diagonal lam' * blockAssemble (fun c => (Yc c b).val)) i j =
        (blockAssemble (fun c => (Yc c b).val) * Matrix.diagonal lam') i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      dsimp [blockAssemble, lam']
      by_cases hij : cls i = cls j
      · simp only [hij, ↓reduceDIte]; ring
      · simp only [hij, ↓reduceDIte, mul_zero, zero_mul]
    have hY_comm (a b : Fin k) : (Y a).val * (Y b).val = (Y b).val * (Y a).val := by
      change blockAssemble (fun c => (Yc c a).val) * blockAssemble (fun c => (Yc c b).val) =
        blockAssemble (fun c => (Yc c b).val) * blockAssemble (fun c => (Yc c a).val)
      rw [hba_mul (fun c => (Yc c a).val) (fun c => (Yc c b).val),
        hba_mul (fun c => (Yc c b).val) (fun c => (Yc c a).val)]
      exact congrArg blockAssemble (funext fun c => hYc_comm c a b)
    let Z : Fin (k + 1) → Matrix.unitaryGroup (Fin n) ℂ := Fin.cases D0 Y
    let V : Fin (k + 1) → Matrix.unitaryGroup (Fin n) ℂ := fun a => Q * Z a * Qinv
    have hV_val (a : Fin (k + 1)) : (V a).val = Q.val * (Z a).val * Q.valᴴ := rfl
    refine ⟨V, ?_, ?_⟩
    · intro a b
      have hZ_comm : (Z a).val * (Z b).val = (Z b).val * (Z a).val := by
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · rfl
        · exact hD0_Y_comm b'
        · exact (hD0_Y_comm a').symm
        · exact hY_comm a' b'
      simp only [hV_val, mul_assoc]
      rw [← mul_assoc Q.valᴴ Q.val, hQ2, one_mul, ← mul_assoc Q.valᴴ Q.val, hQ2, one_mul,
        ← mul_assoc (Z a).val (Z b).val, hZ_comm, mul_assoc]
    · intro a
      have hdist_W : ‖(V a).val - (U a).val‖ = ‖(Z a).val - (W a).val‖ := by
        have hrew : (V a).val - (U a).val = Q.val * ((Z a).val - (W a).val) * Qinv.val := by
          simp only [hV_val, hW_val, Qinv, mul_sub, sub_mul, mul_assoc]
          congr 1
          rw [← mul_assoc Q.val Q.valᴴ, hQ1, one_mul, mul_one]
        rw [hrew, frob_unitary_mul_right, frob_unitary_mul_left]
      rw [hdist_W]
      refine Fin.cases ?_ (fun b => ?_) a
      · have hC : Real.sqrt (n : ℝ) * (n : ℝ) ≤ approxConst (k + 1) n :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        exact hD0_dist.trans (mul_le_mul_of_nonneg_right hC hr_pos.le)
      · have hC : 3 * Real.sqrt (n : ℝ) * approxConst k n + 2 ≤ approxConst (k + 1) n :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        exact (hY_M_dist b).trans (mul_le_mul_of_nonneg_right hC hr_pos.le)

theorem almost_commuting_sun_approx (k N : ℕ) (hN : 1 ≤ N)
    (U : Fin k → SUN N) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hcomm : ∀ a b : Fin k, ‖(U a).val * (U b).val - (U b).val * (U a).val‖ ≤ δ) :
    ∃ V : Fin k → SUN N,
      (∀ a b : Fin k, (V a).val * (V b).val = (V b).val * (V a).val) ∧
      (∀ a : Fin k, ‖(V a).val - (U a).val‖ ≤ (1 + Real.pi / 2) * approxConst k N * Real.sqrt δ) := by
  let Uu : Fin k → Matrix.unitaryGroup (Fin N) ℂ := fun a => ⟨(U a).val, (U a).property.1⟩
  obtain ⟨Vu, hVu_comm, hVu_dist⟩ := almost_commuting_unitary_approx k N Uu δ hδ0 hcomm
  have hcorr (a : Fin k) :
      ∃ ω : ℂ, ‖ω‖ = 1 ∧ (ω • (Vu a).val).det = 1 ∧
        ω • (Vu a).val ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        ‖ω • (Vu a).val - (Vu a).val‖ ≤ (Real.pi / 2) * ‖(Vu a).val - (U a).val‖ := by
    let X : Matrix.unitaryGroup (Fin N) ℂ :=
      ⟨(Uu a).valᴴ * (Vu a).val, Matrix.mem_unitaryGroup_iff.mpr (by
        have hVu : (Vu a).val * (Vu a).valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Vu a).property
        have hUu : (Uu a).valᴴ * (Uu a).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (Uu a).property
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          mul_assoc, ← mul_assoc (Vu a).val, hVu, one_mul, hUu])⟩
    exact central_det_correction hN (Uu a) (Vu a) (U a).property.2 (unitary_diagonalize X)
  choose ω hω1 hωdet hωunit hωdist using hcorr
  let V : Fin k → SUN N := fun a => ⟨ω a • (Vu a).val, ⟨hωunit a, hωdet a⟩⟩
  refine ⟨V, ?_, ?_⟩
  · intro a b
    change (ω a • (Vu a).val) * (ω b • (Vu b).val) = (ω b • (Vu b).val) * (ω a • (Vu a).val)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (ω a) (ω b), hVu_comm a b]
  · intro a
    have hsp : (V a).val - (U a).val = (ω a • (Vu a).val - (Vu a).val) + ((Vu a).val - (U a).val) := by
      change ω a • (Vu a).val - (U a).val = _; abel
    have h1 : ‖(V a).val - (U a).val‖ ≤ (1 + Real.pi / 2) * ‖(Vu a).val - (U a).val‖ := by
      rw [hsp]
      have htri := norm_add_le (ω a • (Vu a).val - (Vu a).val) ((Vu a).val - (U a).val)
      linarith [hωdist a]
    have h2 : 0 ≤ 1 + Real.pi / 2 := by positivity
    calc
      ‖(V a).val - (U a).val‖ ≤ (1 + Real.pi / 2) * ‖(Vu a).val - (U a).val‖ := h1
      _ ≤ (1 + Real.pi / 2) * (approxConst k N * Real.sqrt δ) :=
        mul_le_mul_of_nonneg_left (hVu_dist a) h2
      _ = (1 + Real.pi / 2) * approxConst k N * Real.sqrt δ := by ring

end Digitization.AlmostCommuting
