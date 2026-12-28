module

public import Gromov.CurvedNonlinear.Tools.ScaledRows

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {n q d : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {V : ValuationSubring K}
    {R : RowFrame p E W d}

def matrixD (D : Derivation ℚ K K) (A : Square d K) : Square d K := A.map D

lemma matrixD_apply (D : Derivation ℚ K K) (A : Square d K) (i j : Fin d) :
    matrixD D A i j = D (A i j) := rfl

lemma matrixD_smul (D : Derivation ℚ K K) (t : K) (A : Square d K) :
    matrixD D (t • A) = D t • A + t • matrixD D A := by
  ext i j
  simp [matrixD_apply,Derivation.leibniz,add_comm,mul_comm]

lemma matrixD_mul (D : Derivation ℚ K K) (A B : Square d K) :
    matrixD D (A * B) = matrixD D A * B + A * matrixD D B := by
  ext i j
  simp [matrixD_apply,Matrix.mul_apply,Derivation.leibniz,Finset.sum_add_distrib,add_comm,mul_comm]

lemma columnD_mulVec (D : Derivation ℚ K K) (A : Square d K) (v : Column d K) :
    columnD D (A *ᵥ v) = matrixD D A *ᵥ v + A *ᵥ columnD D v := by
  ext i
  simp [matrixD_apply,columnD,mulVec,dotProduct,Derivation.leibniz,Finset.sum_add_distrib,
    add_comm,mul_comm]

def curvature (E : Fin n → Derivation ℚ K K) (A : Fin n → Square d K) (i j : Fin n) :=
  matrixD (E i) (A j) - matrixD (E j) (A i) + (A i * A j - A j * A i)

lemma curvature_row (R : RowFrame p E W d) (hc : Commutes E)
    (i j : Fin n) (w : Row n q) :
    curvature E R.A i j *ᵥ R.Y w = 0 := by
  have hh := congrArg R.Y (next_commutes i j w)
  have he (x : Column d K) :
      columnD (E i) (columnD (E j) x) = columnD (E j) (columnD (E i) x) :=
    funext fun _ => hc i j _
  simp only [R.conn,columnD_add,columnD_mulVec,mulVec_add,mulVec_mulVec,he] at hh
  rw [curvature,add_mulVec,sub_mulVec,sub_mulVec]
  apply sub_eq_zero.mp
  rw [← sub_eq_zero] at hh
  exact (by convert hh using 1;abel)

theorem frame_flat (R : RowFrame p E W d) (hc : Commutes E) (i j : Fin n) :
    curvature E R.A i j = 0 := by
  let C := curvature E R.A i j
  have hk : Submodule.span K (Set.range R.term) ≤ LinearMap.ker C.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact curvature_row R hc i j (atTerm q u)
  rw [show Submodule.span K (Set.range R.term) = ⊤ from R.full] at hk
  ext a b
  have he : C *ᵥ Pi.single b 1 = 0 := hk Submodule.mem_top
  rw [mulVec_single_one] at he
  exact congrFun he a

def rate (D : Derivation ℚ K K) (a : K) (A : Square d K) := matrixD D A - a • A

def logarithmic (E : Fin n → Derivation ℚ K K) (t : K) (i : Fin n) :=
  E i t / t

lemma rate_scaled (D : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (A : Square d K) :
    rate D (D t / t) (t • A) = t • matrixD D A := by
  rw [rate,matrixD_smul,smul_smul,div_mul_cancel₀ _ ht,add_sub_cancel_left]

theorem scaled_flat (R : RowFrame p E W d) (hc : Commutes E) {t : K} (ht : t ≠ 0)
    (i j : Fin n) :
    scaledMatrix R t i * scaledMatrix R t j - scaledMatrix R t j * scaledMatrix R t i =
      t • (rate (E j) (logarithmic E t j) (scaledMatrix R t i) -
        rate (E i) (logarithmic E t i) (scaledMatrix R t j)) := by
  have hh := frame_flat R hc i j
  unfold curvature at hh
  have he := eq_neg_of_add_eq_zero_right hh
  rw [neg_sub] at he
  unfold scaledMatrix logarithmic
  rw [rate_scaled _ ht,rate_scaled _ ht,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,← smul_sub,← smul_sub,he,← smul_sub]

lemma logarithmic_integral (he : controlledD E V) {t : K} (ht : t ≠ 0) (i : Fin n) :
    logarithmic E t i ∈ V := by
  rw [← V.valuation_le_one_iff,logarithmic,map_div₀,div_le_one₀ (V.valuation.pos_iff.mpr ht)]
  exact he i t

end Gromov.CurvedNonlinear.Characteristic.Simple
end
