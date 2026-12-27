module

public import SquareGap.Range.MixedCharacter

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball

open Sheet (dot)

def scalar (k n : ℕ) : ℝ :=
  su2WeylIntegral (fun z => z ^ k * chebyshevU n z) / ((n : ℝ) + 1)

lemma scalar_eq (k n : ℕ) :
    su2WeylIntegral (fun z => z ^ k * chebyshevU n z) = ((n : ℝ) + 1) * scalar k n := by
  unfold scalar
  rw [mul_div_cancel₀ _ (show (n : ℝ) + 1 ≠ 0 by positivity)]

lemma mixed_self (k n : ℕ) (x : SU2) :
    mixedChar k n x x = ((n : ℝ) + 1) * scalar k n := by
  rw [← scalar_eq]
  exact angular ((continuous_id.pow k).mul (chebyshevU_continuous n)) x

lemma scalar_zero (n : ℕ) : scalar 0 (n+1) = 0 := by
  rw [scalar,su2WeylIntegral_pow_mul_chebyshevU_eq_zero (Nat.zero_lt_succ _),zero_div]

lemma mixed_zero (n : ℕ) (x y : SU2) : mixedChar 0 (n+1) x y = 0 := by
  have eq : mixedChar 0 (n+1) x y = mixedChar 0 (n+1) y y := by
    simp only [mixedChar,pow_zero]
  rw [eq,mixed_self,scalar_zero,mul_zero]

def Raise (n : ℕ) : Prop :=
  ∀ k : ℕ, ((k : ℝ) + n + 4) * scalar (k+1) (n+1) = (k+1 : ℝ) * scalar k n

def Balance (n : ℕ) : Prop :=
  ∀ k : ℕ, ((k : ℝ) + 1 - n) * scalar (k+1) n = (k+1 : ℝ) * scalar k (n+1)

lemma raise_zero : Raise 0 := by
  intro k
  have e := mixed_one k 1 1
  rw [mixed_self,mixed_self,dot_refl] at e
  push_cast at e ⊢
  linarith

lemma balance_zero : Balance 0 := by
  intro k
  have e := su2WeylIntegral_pow_succ_mul_chebyshevU_zero k
  rw [scalar_eq,scalar_eq] at e
  push_cast at e ⊢
  linear_combination ((k : ℝ) + 1) * e

lemma balance_step (n : ℕ) (h : Raise n) : Balance (n+1) := by
  intro k
  have e := su2WeylIntegral_pow_succ_mul_chebyshevU_succ k n
  rw [scalar_eq,scalar_eq,scalar_eq] at e
  push_cast at e ⊢
  apply mul_left_cancel₀ (show (n : ℝ) + 3 ≠ 0 by positivity)
  linear_combination 2 * ((k : ℝ)+1) * e - ((n : ℝ)+1) * h k

lemma raise_step (n : ℕ) (h : Balance n) : Raise (n+1) := by
  intro k
  have e := mixed_next k n 1 1
  rw [mixed_self,mixed_self,mixed_self,dot_refl] at e
  push_cast at e ⊢
  apply mul_left_cancel₀ (show (n : ℝ) + 3 ≠ 0 by positivity)
  linear_combination e - ((n : ℝ)+1) * h k

lemma recurrences (n : ℕ) : Raise n ∧ Balance n := by
  induction n with
  | zero => exact ⟨raise_zero,balance_zero⟩
  | succ n ih => exact ⟨raise_step n ih.2,balance_step n ih.1⟩

lemma mixed_formula (k n : ℕ) (x y : SU2) :
    mixedChar k n x y = scalar k n * chebyshevU n (dot x y) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    have e : mixedChar k 0 x y = mixedChar k 0 x x := by simp only [mixedChar,chebyshevU]
    rw [e,mixed_self]
    simp [chebyshevU]
  | one =>
    cases k with
    | zero => rw [mixed_zero,scalar_zero,zero_mul]
    | succ k =>
      have e := mixed_one k x y
      have z : mixedChar k 0 x y = scalar k 0 := by
        have c : mixedChar k 0 x y = mixedChar k 0 x x := by simp only [mixedChar,chebyshevU]
        rw [c,mixed_self]
        simp
      have h := raise_zero k
      rw [z] at e
      rw [show chebyshevU 1 (dot x y) = 2 * dot x y from rfl]
      push_cast at h
      apply mul_left_cancel₀ (show (k : ℝ) + 4 ≠ 0 by positivity)
      linear_combination e - 2 * dot x y * h
  | more n h j =>
    cases k with
    | zero => rw [mixed_zero,scalar_zero,zero_mul]
    | succ k =>
      have e := mixed_next k n x y
      rw [h,j] at e
      have a := (recurrences (n+1)).1 k
      have b := (recurrences n).2 k
      push_cast at a
      apply mul_left_cancel₀ (show (k : ℝ) + n + 5 ≠ 0 by positivity)
      rw [show chebyshevU (n+2) (dot x y) =
        2 * dot x y * chebyshevU (n+1) (dot x y) - chebyshevU n (dot x y) from rfl]
      linear_combination e - (2 * dot x y * chebyshevU (n+1) (dot x y) -
        chebyshevU n (dot x y)) * a - chebyshevU n (dot x y) * b

end Results.YMSquareBound.Range.Ball
