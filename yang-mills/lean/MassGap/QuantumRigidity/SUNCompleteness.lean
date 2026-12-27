module

public import MassGap.QuantumRigidity.SUNCasimir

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

theorem lie_trace_pair_real (X Y : sunLieAlgebra N) :
    (X.val*Y.val).trace = -(inner ℝ X Y : ℂ) := by
  have hh : star (X.val*Y.val).trace = (X.val*Y.val).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, lie_skew, lie_skew,
      neg_mul, mul_neg, neg_neg, Matrix.trace_mul_comm]
  apply Complex.ext
  · have h : inner ℝ X Y = -(X.val*Y.val).trace.re := sunMatInner_skew X.val Y.val (lie_skew X)
    simp [h]
  · have h := congrArg Complex.im hh
    simp only [Complex.star_def, Complex.conj_im] at h
    simp only [Complex.neg_im,Complex.ofReal_im,neg_zero]
    linarith

/-- Fundamental-generator completeness as a complex-linear matrix contraction. -/
def casimirContract (A : Mat N) : Mat N :=
  ∑ i : BasisIndex N, ((sunLieBasis N i).val*A).trace • (sunLieBasis N i).val

theorem casimirContract_add (A B : Mat N) :
    casimirContract (A+B) = casimirContract A + casimirContract B := by
  unfold casimirContract
  simp_rw [mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]

theorem casimirContract_smul (c : ℂ) (A : Mat N) :
    casimirContract (c • A) = c • casimirContract A := by
  unfold casimirContract
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← smul_smul, Finset.smul_sum]

theorem casimirContract_sub (A B : Mat N) :
    casimirContract (A-B) = casimirContract A - casimirContract B := by
  unfold casimirContract
  simp_rw [mul_sub, Matrix.trace_sub, sub_smul, Finset.sum_sub_distrib]

theorem casimirContract_one (N : ℕ) : casimirContract (1 : Mat N) = 0 := by
  unfold casimirContract
  simp_rw [mul_one, lie_trace, zero_smul]
  simp

theorem casimirContract_lie (X : sunLieAlgebra N) : casimirContract X.val = -X.val := by
  unfold casimirContract
  simp_rw [lie_trace_pair_real, neg_smul]
  rw [Finset.sum_neg_distrib]
  congr 1
  have h := congrArg (fun x : sunLieAlgebra N => x.val) ((sunLieBasis N).sum_repr' X)
  have hh (i : BasisIndex N) : (↑(inner ℝ ((sunLieBasis N) i) X) : ℂ) • (sunLieBasis N i).val =
      (inner ℝ ((sunLieBasis N) i) X) • (sunLieBasis N i).val := by
    ext a b
    rfl
  simp_rw [hh]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using h

theorem traceless_hermPart (A : Mat N) (hA : A.trace = 0) : (hermPart A).val.trace = 0 := by
  change ((1/2:ℝ) • (A+Aᴴ)).trace = 0
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hA, star_zero, add_zero, smul_zero]

theorem traceless_skewPart (A : Mat N) (hA : A.trace = 0) : (skewPart A).val.trace = 0 := by
  change ((1/2:ℝ) • (A-Aᴴ)).trace = 0
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hA, star_zero, sub_zero, smul_zero]

theorem casimirContract_traceless (A : Mat N) (hA : A.trace = 0) :
    casimirContract A = -A := by
  let X : sunLieAlgebra N := ⟨(skewPart A).val, ⟨(mem_skewSpace _).1 (skewPart A).property,
    traceless_skewPart A hA⟩⟩
  let Y : sunLieAlgebra N := ⟨Complex.I • (hermPart A).val, ⟨
    by rw [Matrix.conjTranspose_smul, (mem_hermSpace _).1 (hermPart A).property,
      Complex.star_def,Complex.conj_I,neg_smul],
    by rw [Matrix.trace_smul,traceless_hermPart A hA,smul_zero]⟩⟩
  have hY : (-Complex.I) • Y.val = (hermPart A).val := by
    change (-Complex.I) • (Complex.I • (hermPart A).val) = _
    rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  have hsplit : A = X.val + (-Complex.I) • Y.val := by
    rw [hY]
    have h := (hermSkewEquiv N).left_inv A
    change (hermPart A).val + (skewPart A).val = A at h
    change A = (skewPart A).val + (hermPart A).val
    rw [add_comm,h]
  rw [hsplit,casimirContract_add,casimirContract_smul,casimirContract_lie,casimirContract_lie,
    smul_neg,neg_add]

/-- Fierz completeness for the actual full Frobenius-normalized Lie basis.
No explicit generator enumeration or representation-theoretic formula is
assumed. This is the matrix form of the degree-two contraction. -/
theorem casimirContract_exact (hN : 0 < N) (A : Mat N) :
    casimirContract A = -A + (A.trace/(N:ℂ)) • (1:Mat N) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let c : ℂ := A.trace/(N:ℂ)
  have hc : (A-c • (1:Mat N)).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
    dsimp [c]
    field_simp
    ring
  have hh := casimirContract_traceless (A-c • (1:Mat N)) hc
  rw [casimirContract_sub,casimirContract_smul,casimirContract_one,smul_zero,sub_zero,neg_sub] at hh
  rw [hh]
  dsimp [c]
  abel

theorem trace_pair_contraction (hN : 0 < N) (A B : Mat N) :
    ∑ i : BasisIndex N, ((sunLieBasis N i).val*A).trace *
      ((sunLieBasis N i).val*B).trace = -(A*B).trace + A.trace*B.trace/(N:ℂ) := by
  have h := congrArg (fun C : Mat N => (C*B).trace) (casimirContract_exact hN A)
  unfold casimirContract at h
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    add_mul, neg_mul, one_mul, Matrix.trace_add, Matrix.trace_neg] at h
  rw [h]
  ring

theorem trace_norm_contraction (hN : 0 < N) (U : SUN N) :
    ∑ i : BasisIndex N, ‖((sunLieBasis N i).val*U.val).trace‖^2 =
      (N:ℝ)-‖U.val.trace‖^2/(N:ℝ) := by
  have h := trace_pair_contraction hN U.val U.valᴴ
  have hstar (i : BasisIndex N) :
      ((sunLieBasis N i).val*U.valᴴ).trace =
        -star ((sunLieBasis N i).val*U.val).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,lie_skew,mul_neg,
      Matrix.trace_neg,neg_neg,Matrix.trace_mul_comm]
  simp_rw [hstar,mul_neg,Finset.sum_neg_distrib] at h
  rw [unitary_eq,Matrix.trace_one,Matrix.trace_conjTranspose,Fintype.card_fin] at h
  have hr := congrArg Complex.re h
  simp only [Complex.neg_re,Complex.re_sum,Complex.add_re,Complex.natCast_re,Complex.star_def,
    Complex.mul_conj', Complex.div_re,Complex.normSq_apply,Complex.natCast_im] at hr
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [← Complex.ofReal_pow,Complex.ofReal_re, mul_zero, add_zero] at hr
  field_simp at hr
  have he : (∑ i : BasisIndex N, ‖((sunLieBasis N i).val*U.val).trace‖^2)*(N:ℝ) =
      (N:ℝ)^2-‖U.val.trace‖^2 := by
    apply (mul_left_cancel₀ hn)
    nlinarith only [hr]
  field_simp
  linarith
/-- Entrywise contraction used to resolve the second tensor representation. -/
theorem generator_entry_contraction (hN : 0 < N) (a b c d : Fin N) :
    ∑ i : BasisIndex N, (sunLieBasis N i).val a b * (sunLieBasis N i).val c d =
      -(if a=d ∧ b=c then (1:ℂ) else 0) +
        (if a=b ∧ c=d then (1:ℂ)/(N:ℂ) else 0) := by
  classical
  have hh := congrArg (fun A : Mat N => A a b)
    (casimirContract_exact hN (Matrix.single d c (1:ℂ)))
  unfold casimirContract at hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.neg_apply,Matrix.add_apply,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul, smul_eq_mul] at hh
  rw [show (∑ i : BasisIndex N, (sunLieBasis N i).val a b * (sunLieBasis N i).val c d) =
      ∑ i : BasisIndex N, (sunLieBasis N i).val c d * (sunLieBasis N i).val a b by
        apply Finset.sum_congr rfl; intro i _; ring]
  rw [hh]
  have ht : (Matrix.single d c (1:ℂ)).trace = if c=d then 1 else 0 := by
    by_cases h : c=d
    · subst c
      simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h),h]
  rw [ht]
  by_cases hab : a=b <;> by_cases hcd : c=d <;>
    simp [Matrix.single_apply,Matrix.one_apply,hab,hcd,eq_comm]

theorem casimir_sandwich (hN : 0 < N) (A : Mat N) :
    ∑ i : BasisIndex N, (sunLieBasis N i).val*A*(sunLieBasis N i).val =
      -A.trace • (1:Mat N) + ((1:ℂ)/(N:ℂ)) • A := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply]
  have h : (∑ i : BasisIndex N, ∑ d : Fin N, ∑ c : Fin N,
      (sunLieBasis N i).val a c * A c d * (sunLieBasis N i).val d b) =
      ∑ d : Fin N, ∑ c : Fin N, A c d *
        (∑ i : BasisIndex N, (sunLieBasis N i).val a c * (sunLieBasis N i).val d b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  simp_rw [generator_entry_contraction hN, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : (∑ d : Fin N, ∑ c : Fin N, A c d * (if a=b ∧ c=d then (1:ℂ) else 0)) =
      A.trace * (1:Mat N) a b := by
    by_cases hab : a=b
    · simp [hab,Matrix.trace,Matrix.one_apply]
    · simp [hab]
  have h2 : (∑ d : Fin N, ∑ c : Fin N, A c d * (if a=c ∧ d=b then (1:ℂ)/(N:ℂ) else 0)) =
      ((1:ℂ)/(N:ℂ))*A a b := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  rw [h1,h2]
  ring


end SUNRigidity
end YMMassGap
