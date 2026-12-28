module

public import Mathlib.LinearAlgebra.Trace
public import Gromov.CurvedNonlinear.Tools.FrameCurvature
public import Gromov.CurvedNonlinear.Tools.SpectralProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {d n : ℕ} {K : Type} [Field K] [CharZero K] {A B P : Square d K}

lemma trace_idempotent_ne (hp : IsIdempotentElem P) (hh : P ≠ 0) : trace P ≠ 0 := by
  have he : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul,hp.eq]
  intro hz
  rw [← Matrix.trace_mulVecLin_eq] at hz
  have he' := (LinearMap.IsIdempotentElem.trace_eq_zero_iff he).mp hz
  apply hh
  ext i j
  have h : P *ᵥ Pi.single j 1 = 0 := LinearMap.congr_fun he' _
  rw [mulVec_single_one] at h
  exact congrFun h i

lemma matrixD_trace (D : Derivation ℚ K K) (A : Square d K) :
    D (trace A) = trace (matrixD D A) := by
  simp [trace,matrixD]

lemma projection_orthogonal (D : Derivation ℚ K K)
    (hp : IsIdempotentElem P) (ha : Commute A P) : trace (matrixD D P * A) = 0 := by
  have he := matrixD_mul D P P
  rw [hp.eq] at he
  have h (X : Square d K) (hx : Commute X P) :
      trace (matrixD D P * X) =
        trace (matrixD D P * (P*X)) + trace (matrixD D P * (P*X)) := by
    conv_lhs => rw [he,add_mul,trace_add,Matrix.mul_assoc,Matrix.mul_assoc P,
      trace_mul_comm P,Matrix.mul_assoc,hx.eq]
  have hh := h (P*A) ((Commute.refl P).mul_left ha)
  rw [← Matrix.mul_assoc P,hp.eq] at hh
  have hz := add_left_cancel (hh.symm.trans (add_zero _).symm)
  rw [h A ha,hz,zero_add]

omit [CharZero K] in
lemma trace_eigenvalue {a : K} (hn : IsNilpotent (P * (A - a • 1))) :
    trace (P * A) = a * trace P := by
  have hh := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rwa [mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero] at hh

lemma rate_eigenvalue (D : Derivation ℚ K K) (c : K) {a : K}
    (hp : IsIdempotentElem P) (ha : Commute A P) (hn : IsNilpotent (P * (A - a • 1))) :
    trace (P * rate D c A) = (D a - c*a) * trace P := by
  have hz : D (trace P) = 0 := by
    simpa only [mul_one,← matrixD_trace] using projection_orthogonal D hp (Commute.one_left P)
  have he := congrArg D (trace_eigenvalue hn)
  rw [matrixD_trace,matrixD_mul,trace_add,projection_orthogonal D hp ha,zero_add,
    Derivation.leibniz,hz,smul_zero,zero_add,smul_eq_mul] at he
  rw [rate,mul_sub,Matrix.mul_smul,trace_sub,he,trace_smul,smul_eq_mul,trace_eigenvalue hn]
  ring

def traceCondition (D : Fin n → Derivation ℚ K K) (a : Fin n → K)
    (C : Fin n → Square d K) :=
  ∀ i j, Commute (C i) (C j) ∧ ∀ u v : ℕ,
    trace (C i ^ u * C j ^ v * (rate (D j) (a j) (C i) - rate (D i) (a i) (C j))) = 0

theorem eigen_frobenius {D : Fin n → Derivation ℚ K K} {a ξ : Fin n → K}
    {C : Fin n → Square d K} (h : traceCondition D a C)
    {v : Column d K} (hv : v ≠ 0) (he : ∀ i, v ᵥ* C i = ξ i • v) :
    frobenius D ξ := by
  refine ⟨a,fun i j => ?_⟩
  obtain ⟨P,hp,hi,hA,hB,ha,hb,hz⟩ :=
    joint_projector (h i j).1 (h i j).2 hv (he i) (he j)
  rw [mul_sub,trace_sub,rate_eigenvalue _ _ hi hA ha,rate_eigenvalue _ _ hi hB hb,
    ← sub_mul] at hz
  have hh := (mul_eq_zero.mp hz).resolve_right (trace_idempotent_ne hi hp)
  linear_combination -hh

end Gromov.CurvedNonlinear.Characteristic.Simple
end
