module

public import SquareGap.Range.AngularIntegral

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

lemma char_diff (n : ℕ) :
    ∃ D : ℝ → ℝ, Continuous D ∧ (∀ t, HasDerivAt (chebyshevU n) (D t) t) ∧
      ∀ t, D t * (1 - t ^ 2) = ((n : ℝ) + 2) * t * chebyshevU n t -
        ((n : ℝ) + 1) * chebyshevU (n + 1) t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨fun _ => 0,continuous_const,fun t => hasDerivAt_const t 1,fun t => by
      simp only [chebyshevU,Nat.cast_zero]; ring⟩
  | one =>
    refine ⟨fun _ => 2,continuous_const,fun t => ?_,fun t => ?_⟩
    · simpa only [mul_one] using! (hasDerivAt_id' t).const_mul (2 : ℝ)
    · simp only [chebyshevU,Nat.cast_one]
      ring
  | more n h k =>
    obtain ⟨D,cD,dD,eD⟩ := h
    obtain ⟨E,cE,dE,eE⟩ := k
    refine ⟨fun t => 2 * chebyshevU (n+1) t + 2*t * E t - D t,
      ((continuous_const.mul (chebyshevU_continuous _)).add
        ((continuous_const.mul continuous_id).mul cE)).sub cD,?_,?_⟩
    · intro t
      have u : HasDerivAt (fun z => 2*z) (2 : ℝ) t := by
        simpa only [mul_one] using! (hasDerivAt_id' t).const_mul (2 : ℝ)
      exact (u.fun_mul (dE t)).fun_sub (dD t)
    intro t
    have e := eE t
    simp only [chebyshevU] at e ⊢
    push_cast at e ⊢
    linear_combination 2 * t * e - eD t

def mixedChar (k n : ℕ) (x y : SU2) : ℝ :=
  ∫ g, dot g x ^ k * chebyshevU n (dot g y) ∂su2Haar

lemma char_fun (k n : ℕ) (x y : SU2) :
    Continuous (fun g => dot g x ^ k * chebyshevU n (dot g y)) :=
  ((dot_fun x).pow k).mul ((chebyshevU_continuous n).comp (dot_fun y))

lemma power_dot (k : ℕ) (t : ℝ) :
    HasDerivAt (fun z => z ^ (k+1)) (((k : ℝ) + 1) * t ^ k) t := by
  simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one] using!
    (hasDerivAt_id' t).pow (k+1)

lemma mixed_one (k : ℕ) (x y : SU2) :
    ((k : ℝ) + 4) * mixedChar (k+1) 1 x y =
      2 * (k+1 : ℝ) * dot x y * mixedChar k 0 x y := by
  have e := angular_ibp x y (continuous_const.mul (continuous_id.pow k))
    continuous_const (power_dot k) (fun t => hasDerivAt_const t (1 : ℝ))
  have a (g : SU2) :
      (((k : ℝ) + 1) * dot g x ^ k * 1 * (dot x y - dot g x * dot g y) +
        dot g x ^ (k + 1) * (0 * (1 - dot g y ^ 2) - 3 * dot g y * 1)) =
      (k+1 : ℝ) * dot x y * (dot g x ^ k * chebyshevU 0 (dot g y)) -
        ((k : ℝ) + 4)/2 * (dot g x ^ (k+1) * chebyshevU 1 (dot g y)) := by
    simp only [chebyshevU,pow_succ]
    ring
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq] at e
  simp_rw [a] at e
  rw [integral_sub,integral_const_mul,integral_const_mul] at e
  · unfold mixedChar
    linarith
  · exact (fin_int (char_fun k 0 x y)).const_mul _
  · exact (fin_int (char_fun (k+1) 1 x y)).const_mul _

lemma mixed_next (k n : ℕ) (x y : SU2) :
    ((k : ℝ) + n + 5) * mixedChar (k+1) (n+2) x y =
      (n - (k+1) : ℝ) * mixedChar (k+1) n x y +
        2 * (k+1 : ℝ) * dot x y * mixedChar k (n+1) x y := by
  obtain ⟨D,cD,dD,eD⟩ := char_diff (n+1)
  have e := angular_ibp x y (continuous_const.mul (continuous_id.pow k))
    cD (power_dot k) dD
  have a (g : SU2) :
      (((k : ℝ) + 1) * dot g x ^ k * chebyshevU (n+1) (dot g y) * (dot x y - dot g x * dot g y) +
        dot g x ^ (k + 1) * (D (dot g y) * (1 - dot g y ^ 2) -
          3 * dot g y * chebyshevU (n+1) (dot g y))) =
      (n - (k+1) : ℝ)/2 * (dot g x ^ (k+1) * chebyshevU n (dot g y)) +
        (k+1 : ℝ) * dot x y * (dot g x ^ k * chebyshevU (n+1) (dot g y)) -
        ((k : ℝ) + n + 5)/2 * (dot g x ^ (k+1) * chebyshevU (n+2) (dot g y)) := by
    rw [eD]
    simp only [chebyshevU,pow_succ]
    push_cast
    ring
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq] at e
  simp_rw [a] at e
  have i := (fin_int (μ := su2Haar) (char_fun (k+1) n x y)).const_mul ((n - (k+1) : ℝ)/2)
  have j := (fin_int (μ := su2Haar) (char_fun k (n+1) x y)).const_mul ((k+1 : ℝ) * dot x y)
  rw [integral_sub,integral_add i j,integral_const_mul,
    integral_const_mul,integral_const_mul] at e
  · unfold mixedChar
    linarith
  · exact i.add j
  exact (fin_int (char_fun (k+1) (n+2) x y)).const_mul _

end Results.YMSquareBound.Range.Ball
