module

public import Conway99.OddReversal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma det_add_plane {M : Matrix V V ℚ} (h : M.det ≠ 0)
    (U : Matrix V (Fin 2) ℚ) (T : Matrix (Fin 2) V ℚ) :
    (M + U * T).det * M.det =
      (M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) + T * M.adjugate * U).det := by
  have a : M.det • M⁻¹ = M.adjugate := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ h,one_smul]
  rw [Matrix.det_add_mul U T (isUnit_iff_ne_zero.mpr h)]
  have b : M.det • (1 + T * M⁻¹ * U) =
      M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) + T * M.adjugate * U := by
    rw [smul_add,← Matrix.smul_mul,← Matrix.mul_smul,a]
  rw [← b,Matrix.det_smul,Fintype.card_fin]
  ring

lemma cast_scale {I J R : Type*} [CommRing R] (f : ℤ →+* R)
    (d : ℤ) (M : Matrix I J ℤ) : (d • M).map f = f d • (M.map f) := by
  exact Matrix.map_smulₛₗ f f d (fun _ => by simp [smul_eq_mul]) _

lemma det_add_plane_int {M : Matrix V V ℤ} (h : M.det ≠ 0)
    (U : Matrix V (Fin 2) ℤ) (T : Matrix (Fin 2) V ℤ) :
    (M + U * T).det * M.det =
      (M.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) + T * M.adjugate * U).det := by
  let f := Int.castRingHom ℚ
  have e : (f.mapMatrix M).det ≠ 0 := by
    rw [← f.map_det]
    change (M.det : ℚ) ≠ 0
    exact_mod_cast h
  have a := det_add_plane e (U.map f) (T.map f)
  apply (show Function.Injective f from Int.cast_injective)
  rw [map_mul,f.map_det,f.map_det,f.map_det]
  have b : M.adjugate.map f = (M.map f).adjugate := f.map_adjugate M
  simp only [RingHom.mapMatrix_apply,Matrix.map_add f (map_add f),Matrix.map_mul,b,cast_scale,
    Matrix.map_one f (map_zero f) (map_one f),f.map_det]
  exact a

lemma quarter_transpose : quarterᵀ = -quarter := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma quarter_square : quarter * quarter = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quarter,Matrix.mul_apply,Fin.sum_univ_two]

lemma plane_skew (M : Matrix (Fin 2) (Fin 2) ℤ) (e : Mᵀ = -M) :
    M = (-(M 1 0)) • quarter := by
  have f (i j : Fin 2) : M j i = -M i j := congrArg (fun N => N i j) e
  have a := f 0 0
  have b := f 1 1
  have c := f 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarter] <;> omega

def pivot (M : Matrix V V ℤ) (U : Matrix V (Fin 2) ℤ) := (Uᵀ * M.adjugate * U) 1 0

omit [Fintype V] [DecidableEq V] in
lemma pencil_transpose (U : Matrix V (Fin 2) ℤ) : (pencil U)ᵀ = -pencil U := by
  rw [pencil,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,quarter_transpose,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

lemma plane_scalar {M : Matrix V V ℤ} {U : Matrix V (Fin 2) ℤ}
    (sk : (Uᵀ * M.adjugate * U)ᵀ = -(Uᵀ * M.adjugate * U)) :
    quarter * Uᵀ * M.adjugate * U = (pivot M U) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,plane_skew _ sk,
    Matrix.mul_smul,quarter_square,smul_neg,neg_smul,neg_neg]
  rfl

lemma pencil_flip {M : Matrix V V ℤ} {U : Matrix V (Fin 2) ℤ} (h : M.det ≠ 0)
    (sk : (Uᵀ * M.adjugate * U)ᵀ = -(Uᵀ * M.adjugate * U)) :
    (M - (2 : ℤ) • pencil U).det * M.det = (M.det - 2 * pivot M U)^2 := by
  have a := det_add_plane_int h U ((-2 : ℤ) • (quarter * Uᵀ))
  rw [Matrix.mul_smul,← Matrix.mul_assoc,← show pencil U = U * quarter * Uᵀ from rfl,neg_smul,
    ← sub_eq_add_neg,Matrix.smul_mul,Matrix.smul_mul,plane_scalar sk,smul_smul,
    ← add_smul,Matrix.det_smul,Matrix.det_one,Fintype.card_fin] at a
  simpa [sub_eq_add_neg] using a

end Conway99.Transport
