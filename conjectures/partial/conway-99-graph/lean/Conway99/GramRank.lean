module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

section GramRank

theorem mulVec_eq_zero_of_form_eq_zero {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (c : ℤ)
    (_hc : 0 < c) (hsymm : G.IsSymm) (hGG : G * G = c • G) (x : Fin n → ℤ)
    (hx : x ⬝ᵥ (G *ᵥ x) = 0) : G *ᵥ x = 0 := by
  have h : (G *ᵥ x) ⬝ᵥ (G *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, Matrix.mulVec_mulVec, hGG,
      Matrix.smul_mulVec, smul_dotProduct, dotProduct_comm, hx, smul_zero]
  exact dotProduct_self_eq_zero.mp h

lemma eq_zero_of_mul_self_eq_smul_of_trace_eq_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ)
    (k : ℤ) (hk : k ≠ 0) (hNN : N * N = k • N) (htr : N.trace = 0) : N = 0 := by
  have hk' : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  set N' : Matrix (Fin n) (Fin n) ℚ := N.map (Int.castRingHom ℚ) with hN'
  have hNN' : N' * N' = (k : ℚ) • N' := by
    rw [hN', ← Matrix.map_mul, hNN]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      smul_eq_mul, map_mul, eq_intCast]
  have htr' : N'.trace = 0 := by
    have h : N'.trace = ((N.trace : ℤ) : ℚ) := by
      simp [hN', Matrix.trace]
    rw [h, htr, Int.cast_zero]
  set E : Matrix (Fin n) (Fin n) ℚ := (k : ℚ)⁻¹ • N' with hE
  have hEE : E * E = E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, hNN', smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hk', mul_one]
  have hf : IsIdempotentElem E.mulVecLin := by
    change E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hEE]
  have htrE : LinearMap.trace ℚ _ E.mulVecLin = 0 := by
    rw [Matrix.trace_mulVecLin_eq, hE, Matrix.trace_smul, htr', smul_zero]
  have hlin : E.mulVecLin = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hf htrE
  have hE0 : E = 0 := Matrix.mulVecLin_injective (hlin.trans Matrix.mulVecLin_zero.symm)
  have hN0 : N' = 0 := by
    have h : (k : ℚ) • E = N' := by rw [hE, smul_smul, mul_inv_cancel₀ hk', one_smul]
    rw [← h, hE0, smul_zero]
  ext i j
  have h := congrFun (congrFun hN0 i) j
  rw [hN', Matrix.map_apply, Matrix.zero_apply, eq_intCast, Int.cast_eq_zero] at h
  exact h

theorem entry_eq_of_trace {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (hc : c ≠ 0)
    (hGG : G * G = c • G) (htr : G.trace = r * c) (b : Fin r → Fin n)
    (Q : Matrix (Fin r) (Fin r) ℤ) (D : ℤ) (hD : D ≠ 0)
    (hQ : G.submatrix b b * Q = D • (1 : Matrix (Fin r) (Fin r) ℤ)) (s t : Fin n) :
    D * G s t = ∑ i, ∑ j, G s (b i) * Q i j * G (b j) t := by
  set C : Matrix (Fin n) (Fin r) ℤ := G.submatrix id b with hC
  set R : Matrix (Fin r) (Fin n) ℤ := G.submatrix b id with hR
  have hRC : R * C = c • G.submatrix b b := by
    rw [hR, hC, ← Matrix.submatrix_mul G G b id b Function.bijective_id, hGG]
    rfl
  have hGC : G * C = c • C := by
    have h := Matrix.submatrix_mul G G id id b Function.bijective_id
    rw [Matrix.submatrix_id_id, hGG] at h
    exact h.symm
  have hRG : R * G = c • R := by
    have h := Matrix.submatrix_mul G G b id id Function.bijective_id
    rw [Matrix.submatrix_id_id, hGG] at h
    exact h.symm
  set T : Matrix (Fin n) (Fin n) ℤ := C * Q * R with hT
  have hTT : T * T = (c * D) • T := by
    calc T * T = C * Q * (R * C) * Q * R := by simp only [hT, Matrix.mul_assoc]
      _ = c • (C * Q * (G.submatrix b b * Q) * R) := by
          rw [hRC]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (c * D) • T := by
          rw [hQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have hGT : G * T = c • T := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGC, Matrix.smul_mul, Matrix.smul_mul]
  have hTG : T * G = c • T := by
    rw [hT, Matrix.mul_assoc, hRG, Matrix.mul_smul]
  have htrT : T.trace = c * D * r := by
    rw [hT, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRC, Matrix.smul_mul, hQ,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  have hNN : (D • G - T) * (D • G - T) = (c * D) • (D • G - T) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hGG, hGT, hTG,
      hTT]
    module
  have htrN : (D • G - T).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, htr, htrT, smul_eq_mul]
    ring
  have hN := eq_zero_of_mul_self_eq_smul_of_trace_eq_zero (D • G - T) (c * D)
    (mul_ne_zero hc hD) hNN htrN
  have h := congrFun (congrFun hN s) t
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, sub_eq_zero] at h
  rw [h, hT, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

end GramRank

end Conway99
