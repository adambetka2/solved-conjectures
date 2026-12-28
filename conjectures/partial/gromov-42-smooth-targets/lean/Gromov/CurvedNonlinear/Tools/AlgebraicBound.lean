module

public import Gromov.CurvedNonlinear.Tools.RootRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open Polynomial

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {P Q : K[X]} {a b : K} {r c d : Γ}
variable [CharZero K] {D : Derivation ℚ K K}

lemma at_root (h : controlled v (v a) c P)
    (hc : ∀ i, v (D (P.coeff i)) ≤ v (P.coeff i))
    (ha : eval a P = 0) : v (eval a P.derivative) * v (D a) ≤ c := by
  have he := D.apply_eval_eq a P
  rw [ha,map_zero,smul_eq_mul] at he
  rw [← map_mul,eq_neg_of_add_eq_zero_right he.symm,v.map_neg]
  change v ((D.mapCoeffs P).coeff.sum (fun i z => a ^ i • z)) ≤ c
  apply v.map_sum_le
  intro i _
  change v (a^i * D (P.coeff i)) ≤ c
  rw [map_mul,map_pow,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hc i) zero_le).trans (h i)

lemma critical_value [IsAlgClosed K] (hv : unramifiedIntegers v) (ha : eval a P = 0)
    (hd : eval a P.derivative ≠ 0)
    (ht : ∀ b : K, b = 0 ∨ eval b P.derivative = 0 →
      v (D b) ≤ v b ∧ ∀ i, v (D ((taylor b P).coeff i)) ≤ v ((taylor b P).coeff i)) :
    v (D a) ≤ v a := by
  obtain ⟨b,hb,hx,hy,hg⟩ := critical_radius hv ha hd
  obtain ⟨hb',hc⟩ := ht b hb
  have hz : eval (a-b) (taylor b P) = 0 := by rw [taylor_eval,sub_add_cancel,ha]
  have hw := at_root hg hc hz
  rw [← taylor_derivative,taylor_eval,sub_add_cancel,
    mul_le_mul_iff_right₀ (v.pos_iff.mpr hd)] at hw
  have hh := (v.map_add (D (a-b)) (D b)).trans (max_le (hw.trans hx) (hb'.trans hy))
  rwa [← map_add,sub_add_cancel] at hh

variable {F : Type} [Field F] [Algebra F K]

omit [CharZero K] in
lemma critical_field (hb : IsIntegral F b) (R : F[X]) :
    IsIntegral F (aeval b R) ∧ (minpoly F (aeval b R)).natDegree ≤ (minpoly F b).natDegree := by
  let L := IntermediateField.adjoin F ({b} : Set K)
  let t : L := ⟨b,IntermediateField.mem_adjoin_simple_self F b⟩
  let _ : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hb
  have he : aeval b R = L.val (aeval t R) := aeval_algHom_apply L.val t _
  rw [he,minpoly.algHom_eq L.val L.val.injective]
  exact ⟨(IsIntegral.of_finite F (aeval t R)).map L.val,
    (minpoly.natDegree_le (aeval t R)).trans_eq (IntermediateField.adjoin.finrank hb)⟩

theorem algebraic_bound [IsAlgClosed K] (hv : unramifiedIntegers v)
    (h : ∀ a : F, v (D (algebraMap F K a)) ≤ v (algebraMap F K a)) (ha : IsIntegral F a) :
    v (D a) ≤ v a := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap F K).injective).mpr inferInstance
  generalize he : (minpoly F a).natDegree = k
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    let R := minpoly F a
    let P := R.map (algebraMap F K)
    have hP : eval a P = 0 := by rw [eval_map_algebraMap]; exact minpoly.aeval F a
    have hd : eval a P.derivative ≠ 0 := by
      rw [derivative_map,eval_map_algebraMap]
      exact (minpoly.irreducible ha).separable.aeval_derivative_ne_zero (minpoly.aeval F a)
    apply critical_value hv hP hd
    intro b hb
    rcases hb with rfl|hb
    · refine ⟨by simp,fun i => ?_⟩
      rw [taylor_zero,coeff_map]
      exact h _
    rw [derivative_map,eval_map_algebraMap] at hb
    have hn : R.derivative ≠ 0 := by
      intro hz
      rw [derivative_map,hz,Polynomial.map_zero,eval_zero] at hd
      contradiction
    have hb' : IsIntegral F b := IsAlgebraic.isIntegral ⟨_,hn,hb⟩
    have hk : (minpoly F b).natDegree < k := by
      rw [← he]
      exact (natDegree_le_of_dvd (minpoly.dvd F b hb) hn).trans_lt
        (natDegree_derivative_lt (minpoly.natDegree_pos ha).ne')
    refine ⟨ih _ hk hb' rfl,fun i => ?_⟩
    rw [taylor_coeff,hasseDeriv_map,eval_map_algebraMap]
    obtain ⟨hi,hj⟩ := critical_field hb' ((hasseDeriv i) R)
    exact ih _ (hj.trans_lt hk) hi rfl

end Gromov.CurvedNonlinear.Characteristic.Simple
end
