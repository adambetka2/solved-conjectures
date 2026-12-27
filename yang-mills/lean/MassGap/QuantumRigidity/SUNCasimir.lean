module

public import MassGap.QuantumRigidity.SUNDimension
public import MassGap.QuantumRigidity.SUNMoments
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Matrix
open scoped Matrix BigOperators Matrix.Norms.Frobenius
namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

theorem unitary_left_inverse (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property

theorem unitary_right_inverse (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property

theorem unitary_adj_mem (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U.valᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, unitary_left_inverse]

def unitaryAdj (U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨U.valᴴ,unitary_adj_mem U⟩

theorem unitary_conj_lie_mem (U : Matrix.unitaryGroup (Fin N) ℂ) (X : sunLieAlgebra N) :
    U.val * X.val * U.valᴴ ∈ sunLieAlgebra N := by
  refine ⟨?_,?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, lie_skew]
    simp [neg_mul,mul_neg,mul_assoc]
  · rw [Matrix.trace_mul_comm, ← mul_assoc, unitary_left_inverse, one_mul, lie_trace]

def lieConj (U : Matrix.unitaryGroup (Fin N) ℂ) : sunLieAlgebra N ≃ₗ[ℝ] sunLieAlgebra N where
  toFun X := ⟨U.val * X.val * U.valᴴ,unitary_conj_lie_mem U X⟩
  invFun X := ⟨U.valᴴ * X.val * U.val, by
    have h := unitary_conj_lie_mem (unitaryAdj U) X
    simpa only [unitaryAdj, Matrix.conjTranspose_conjTranspose] using h⟩
  left_inv X := by
    apply Subtype.ext
    change U.valᴴ * (U.val * X.val * U.valᴴ) * U.val = X.val
    simp only [mul_assoc]
    rw [unitary_left_inverse, mul_one, ← mul_assoc, unitary_left_inverse, one_mul]
  right_inv X := by
    apply Subtype.ext
    change U.val * (U.valᴴ * X.val * U.val) * U.valᴴ = X.val
    simp only [mul_assoc]
    rw [unitary_right_inverse, mul_one, ← mul_assoc, unitary_right_inverse, one_mul]
  map_add' X Y := by
    apply Subtype.ext
    change U.val*(X.val+Y.val)*U.valᴴ = U.val*X.val*U.valᴴ+U.val*Y.val*U.valᴴ
    rw [mul_add, add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change U.val*(c • X.val)*U.valᴴ = c • (U.val*X.val*U.valᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem lieConj_apply (U : Matrix.unitaryGroup (Fin N) ℂ) (X : sunLieAlgebra N) :
    (lieConj U X).val = U.val*X.val*U.valᴴ := rfl

theorem lieConj_inner (U : Matrix.unitaryGroup (Fin N) ℂ) (X Y : sunLieAlgebra N) :
    inner ℝ (lieConj U X) (lieConj U Y) = inner ℝ X Y := by
  change ((U.val*X.val*U.valᴴ)ᴴ * (U.val*Y.val*U.valᴴ)).trace.re =
    (X.valᴴ*Y.val).trace.re
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h : (U.val * (X.valᴴ * U.valᴴ)) * (U.val * Y.val * U.valᴴ) =
      U.val*(X.valᴴ*Y.val)*U.valᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc U.valᴴ U.val,unitary_left_inverse,one_mul]
  rw [h, Matrix.trace_mul_comm, ← mul_assoc, unitary_left_inverse, one_mul]

def lieConjIso (U : Matrix.unitaryGroup (Fin N) ℂ) :
    sunLieAlgebra N ≃ₗᵢ[ℝ] sunLieAlgebra N :=
  (lieConj U).isometryOfInner (lieConj_inner U)

abbrev BasisIndex (N : ℕ) := Fin (Module.finrank ℝ (sunLieAlgebra N))

/-- The sum of squares is intrinsic to the real Frobenius orthonormal basis.
A direct Parseval argument in the actual Lie subspace proves this. -/
theorem sum_squares_basis (b c : OrthonormalBasis (BasisIndex N) ℝ (sunLieAlgebra N)) :
    ∑ j : BasisIndex N, (b j).val*(b j).val =
      ∑ i : BasisIndex N, (c i).val*(c i).val := by
  classical
  let a (i j : BasisIndex N) : ℝ := inner ℝ (c i) (b j)
  have hb (j : BasisIndex N) : (b j).val = ∑ i : BasisIndex N, a i j • (c i).val := by
    have hh := congrArg (fun x : sunLieAlgebra N => x.val) (c.sum_repr' (b j))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, a] using hh.symm
  have hp (i k : BasisIndex N) :
      ∑ j : BasisIndex N, a i j * a k j = if i = k then 1 else 0 := by
    have hh := b.sum_inner_mul_inner (c i) (c k)
    simp only [a]
    calc
      _ = inner ℝ (c i) (c k) := by simpa only [real_inner_comm (c k) _] using hh
      _ = _ := (orthonormal_iff_ite.1 c.orthonormal) i k
  calc
    _ = ∑ j : BasisIndex N, ∑ i : BasisIndex N, ∑ k : BasisIndex N,
        (a i j*a k j) • ((c i).val*(c k).val) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hb j, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ i : BasisIndex N, ∑ k : BasisIndex N,
        (∑ j : BasisIndex N, a i j*a k j) • ((c i).val*(c k).val) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    _ = _ := by
      simp_rw [hp]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · simp

def casimirMatrix (N : ℕ) : Mat N :=
  ∑ i : BasisIndex N, (sunLieBasis N i).val*(sunLieBasis N i).val

theorem casimir_conj (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U.val * casimirMatrix N * U.valᴴ = casimirMatrix N := by
  let b := sunLieBasis N
  let c := b.map (lieConjIso U)
  have hh := sum_squares_basis c b
  simp only [OrthonormalBasis.map_apply,c,lieConjIso,LinearEquiv.coe_isometryOfInner,lieConj_apply] at hh
  unfold casimirMatrix
  change U.val * (∑ i, (b i).val*(b i).val) * U.valᴴ = ∑ i, (b i).val*(b i).val
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [← hh]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc]
  rw [← mul_assoc U.valᴴ U.val,unitary_left_inverse,one_mul]

theorem casimir_commutes (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U.val * casimirMatrix N = casimirMatrix N * U.val := by
  have h := congrArg (fun A : Mat N => A * U.val) (casimir_conj U)
  simpa only [mul_assoc,unitary_left_inverse,mul_one] using h

theorem casimir_offdiag_zero (i j : Fin N) (hij : i ≠ j) : casimirMatrix N i j = 0 := by
  let D : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨Matrix.diagonal (singleSign i),singleSign_unitary i⟩
  have h := congrArg (fun A : Mat N => A i j) (casimir_commutes D)
  change (diagonal (singleSign i)*casimirMatrix N) i j =
      (casimirMatrix N*diagonal (singleSign i)) i j at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  simp [singleSign,Ne.symm hij] at h
  linear_combination -(1/2:ℂ)*h

theorem casimir_diag_eq (i j : Fin N) : casimirMatrix N i i = casimirMatrix N j j := by
  let U : Matrix.unitaryGroup (Fin N) ℂ := ⟨Matrix.swap ℂ i j,
    Matrix.mem_unitaryGroup_iff.mpr (by rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_swap,Matrix.swap_mul_self])⟩
  have h := congrArg (fun A : Mat N => A i j) (casimir_commutes U)
  change (Matrix.swap ℂ i j*casimirMatrix N) i j = (casimirMatrix N*Matrix.swap ℂ i j) i j at h
  rw [Matrix.swap_mul_apply_left, Matrix.mul_swap_apply_right] at h
  exact h.symm

/-- Every orthonormal generator has the prescribed trace normalization. -/
theorem basis_square_trace_re (i : BasisIndex N) :
    ((sunLieBasis N i).val*(sunLieBasis N i).val).trace.re = -1 := by
  have hh := (sunLieBasis N).orthonormal.norm_eq_one i
  have hp := real_inner_self_eq_norm_sq (sunLieBasis N i)
  rw [hh,one_pow] at hp
  change ((sunLieBasis N i).valᴴ*(sunLieBasis N i).val).trace.re = 1 at hp
  rw [lie_skew, neg_mul, Matrix.trace_neg, Complex.neg_re] at hp
  linarith

theorem casimir_trace_re (N : ℕ) :
    (casimirMatrix N).trace.re = -(Module.finrank ℝ (sunLieAlgebra N):ℝ) := by
  unfold casimirMatrix
  rw [Matrix.trace_sum, Complex.re_sum]
  simp_rw [basis_square_trace_re]
  simp

/-- Full matrix Casimir is scalar; its real part fixes the physical
fundamental normalization. -/
theorem casimir_real_diag (hN : 0 < N) (i : Fin N) :
    (casimirMatrix N i i).re = -((N^2-1:ℕ):ℝ)/(N:ℝ) := by
  have h := casimir_trace_re N
  rw [Matrix.trace,Complex.re_sum] at h
  change (∑ j : Fin N, (casimirMatrix N j j).re) = _ at h
  have hs : (∑ j : Fin N, (casimirMatrix N j j).re) = (N:ℝ)*(casimirMatrix N i i).re := by
    simp_rw [casimir_diag_eq (N := N) _ i]
    simp
  rw [hs,sunLie_finrank hN] at h
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  apply (eq_div_iff hn).2
  linarith

theorem casimir_hermitian (N : ℕ) : (casimirMatrix N)ᴴ = casimirMatrix N := by
  unfold casimirMatrix
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_mul,lie_skew,neg_mul, mul_neg,neg_neg]

/-- Exact fundamental Casimir, with Frobenius normalization, for the actual
complete orthonormal Lie basis. -/
theorem casimir_exact (hN : 0 < N) :
    casimirMatrix N = (((-((N^2-1:ℕ):ℝ)/(N:ℝ)):ℝ):ℂ) • (1 : Mat N) := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hreal := casimir_real_diag hN i
    have hi := congrArg (fun A : Mat N => (A i i).im) (casimir_hermitian N)
    change (star (casimirMatrix N i i)).im = (casimirMatrix N i i).im at hi
    rw [Complex.star_def,Complex.conj_im] at hi
    have him : (casimirMatrix N i i).im = 0 := by linarith
    apply Complex.ext
    · simpa [Matrix.smul_apply] using hreal
    · simp [Matrix.smul_apply, him]
  · rw [casimir_offdiag_zero i j hij,Matrix.smul_apply,Matrix.one_apply_ne hij,smul_zero]

end SUNRigidity
end YMMassGap
