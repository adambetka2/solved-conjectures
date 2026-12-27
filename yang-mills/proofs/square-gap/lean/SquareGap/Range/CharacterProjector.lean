module

public import SquareGap.Range.CharacterMoment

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

def triple (k m n : ℕ) (x y : SU2) : ℝ :=
  ∫ g, dot g x ^ k * chebyshevU m (dot g x) * chebyshevU n (dot g y) ∂su2Haar

lemma triple_int (k m n : ℕ) (x y : SU2) :
    Integrable (fun g => dot g x ^ k * chebyshevU m (dot g x) * chebyshevU n (dot g y))
      su2Haar :=
  fin_int ((char_fun k m x x).mul ((chebyshevU_continuous n).comp (dot_fun y)))

lemma triple_form (k m n : ℕ) (x : SU2) :
    ∃ d : ℝ, ∀ y, triple k m n x y = d * chebyshevU n (dot x y) := by
  induction m using Nat.twoStepInduction generalizing k with
  | zero =>
    refine ⟨scalar k n,fun y => ?_⟩
    rw [← mixed_formula]
    simp only [triple,chebyshevU,mul_one,mixedChar]
  | one =>
    refine ⟨2 * scalar (k+1) n,fun y => ?_⟩
    rw [mul_assoc,← mixed_formula]
    unfold triple mixedChar
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    simp only [chebyshevU,pow_succ]
    ring
  | more m h j =>
    obtain ⟨d,hd⟩ := h k
    obtain ⟨e,he⟩ := j (k+1)
    refine ⟨2 * e - d,fun y => ?_⟩
    rw [sub_mul,mul_assoc,← hd y,← he y]
    unfold triple
    rw [← integral_const_mul,← integral_sub ((triple_int _ _ _ _ _).const_mul _)
      (triple_int _ _ _ _ _)]
    apply integral_congr_ae
    filter_upwards with g
    simp only [chebyshevU,pow_succ]
    ring

theorem char_projector : CharProjector := by
  intro m n x y
  obtain ⟨d,hd⟩ := triple_form 0 m n x
  have e : triple 0 m n x x = if m = n then 1 else 0 := by
    simp only [triple,pow_zero,one_mul]
    rw [← su2_char_orthonormal]
    exact angular ((chebyshevU_continuous m).mul (chebyshevU_continuous n)) x
  rw [hd,dot_refl,chebyshevU_one] at e
  have h := hd y
  simp only [triple,pow_zero,one_mul] at h
  rw [h]
  split_ifs at e ⊢ with a
  · subst n
    apply (eq_div_iff (show (m : ℝ)+1 ≠ 0 by positivity)).mpr
    linear_combination chebyshevU m (dot x y) * e
  · have z := (mul_eq_zero.mp e).resolve_right (by positivity)
    rw [z,zero_mul]

end Results.YMSquareBound.Range.Ball
