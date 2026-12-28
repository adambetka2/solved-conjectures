module

public import Gromov.CurvedNonlinear.Tools.RowFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {d : ℕ} {R K : Type} [CommRing R] [Field K]

def commSum (A O : Square d R) : ℕ → Square d R
  | 0 => O
  | k+1 => A * commSum A O k + O * A^(k+1)

lemma commSum_identity {A B O : Square d R} {t : R}
    (h : A * B - B * A = t • O) (k : ℕ) :
    A^(k+1) * B - B * A^(k+1) = t • commSum A O k := by
  induction k with
  | zero => rw [pow_one,commSum];exact h
  | succ k ih =>
    rw [commSum,smul_add,← Matrix.mul_smul,← Matrix.smul_mul,← ih,← h,
      pow_succ' A (k+1),mul_sub,sub_mul]
    simp only [Matrix.mul_assoc]
    abel

lemma commSum_trace [IsDomain R] {A B O : Square d R} {t : R} (ht : t ≠ 0)
    (h : A * B - B * A = t • O) (k b : ℕ) :
    trace (commSum A O k * B^b) = 0 := by
  apply mul_left_cancel₀ ht
  rw [mul_zero,← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← commSum_identity h,sub_mul,
    trace_sub,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm B,Matrix.mul_assoc]
  rw [← pow_succ',← pow_succ,sub_self]

lemma commSum_commuting {A B : Square d R} (h : Commute A B) (O : Square d R) (k a b : ℕ) :
    trace (A^a * B^b * commSum A O k) =
      (k+1:R) * trace (A^(a+k) * B^b * O) := by
  induction k generalizing a with
  | zero => simp [commSum]
  | succ k ih =>
    rw [commSum,mul_add,trace_add,← Matrix.mul_assoc _ A,
      Matrix.mul_assoc (A^a) _ A,← (h.pow_right b).eq,← Matrix.mul_assoc,← pow_succ,ih]
    rw [trace_mul_cycle' _ O,← Matrix.mul_assoc,← Matrix.mul_assoc,← pow_add,
      show k+1+a = a+(k+1) by omega,show a+1+k = a+(k+1) by omega,Nat.cast_succ]
    ring

lemma commSum_map (r : R →+* K) (A O : Square d R) (k : ℕ) :
    r.mapMatrix (commSum A O k) = commSum (r.mapMatrix A) (r.mapMatrix O) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [commSum,map_add,map_mul,map_mul,map_pow,ih,commSum]

lemma trace_mapMatrix (r : R →+* K) (A : Square d R) :
    r (trace A) = trace (r.mapMatrix A) := by
  simp [trace]

lemma mapMatrix_smul (r : R →+* K) (a : R) (A : Square d R) :
    r.mapMatrix (a • A) = r a • r.mapMatrix A := by
  ext i j
  simp

lemma residue_commute {A B O : Square d R} {t : R}
    (h : A * B - B * A = t • O) {r : R →+* K} (hr : r t = 0) :
    Commute (r.mapMatrix A) (r.mapMatrix B) := by
  have hh := congrArg r.mapMatrix h
  rw [map_sub,map_mul,map_mul,mapMatrix_smul,hr,zero_smul] at hh
  exact sub_eq_zero.mp hh

theorem residue_trace [IsDomain R] [CharZero K] {A B O : Square d R} {t : R}
    (ht : t ≠ 0) (h : A * B - B * A = t • O) {r : R →+* K} (hr : r t = 0) (a b : ℕ) :
    trace (r.mapMatrix A ^ a * r.mapMatrix B ^ b * r.mapMatrix O) = 0 := by
  have hh := congrArg r (commSum_trace ht h a b)
  rw [trace_mapMatrix,map_mul,commSum_map,map_pow,map_zero,trace_mul_comm] at hh
  have he := commSum_commuting (residue_commute h hr) (r.mapMatrix O) a 0 b
  rw [pow_zero,one_mul,zero_add,hh] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero a)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
