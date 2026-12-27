module

public import MassGap.QuantumRigidity.SUNHaar
public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Matrix

namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

theorem continuous_entry (i j : Fin N) : Continuous (fun U : SUN N => U.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtypeVal : Continuous (fun U : SUN N => U.val)))

theorem continuous_re_entry (i j : Fin N) : Continuous (fun U : SUN N => (U.val i j).re) :=
  Complex.continuous_re.comp (continuous_entry i j)

theorem continuous_im_entry (i j : Fin N) : Continuous (fun U : SUN N => (U.val i j).im) :=
  Complex.continuous_im.comp (continuous_entry i j)

private theorem cint {f : SUN N → ℝ} (h : Continuous f) : Integrable f (sunHaar N) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The determinant-one phase matrix gives exact imaginary/real symmetry on
a row, not an ensemble approximation. -/
def rowPhases (i k j : Fin N) : ℂ :=
  if j = i then Complex.I else if j = k then -Complex.I else 1

theorem rowPhases_prod (i k : Fin N) (hik : i ≠ k) :
    ∏ j : Fin N, rowPhases i k j = 1 := by
  classical
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hk : k ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hk]
  have hrest : ∏ j ∈ ((Finset.univ : Finset (Fin N)).erase i).erase k, rowPhases i k j = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hjk := (Finset.mem_erase.mp hj).1
    have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [rowPhases, hji, hjk]
  rw [hrest]
  simp [rowPhases, Ne.symm hik, Complex.I_mul_I]

def rowPhase (i k : Fin N) (hik : i ≠ k) : SUN N :=
  ⟨Matrix.diagonal (rowPhases i k), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    apply Matrix.diagonal_mem_unitary.mpr
    rw [Unitary.mem_iff]
    constructor <;> ext j <;> by_cases hj : j = i <;> by_cases hk : j = k <;>
      simp [rowPhases, hj, hk, Ne.symm hik, Complex.I_mul_I],
    by rw [Matrix.det_diagonal]; exact rowPhases_prod i k hik⟩⟩

theorem rowPhase_mul_entry (i k : Fin N) (hik : i ≠ k) (U : SUN N) (j : Fin N) :
    ((rowPhase i k hik) * U).val i j = Complex.I * U.val i j := by
  change (Matrix.diagonal (rowPhases i k) * U.val) i j = _
  rw [Matrix.diagonal_mul]
  simp [rowPhases]

/-- A row permutation accompanied by the compensating row sign, so it
belongs to the actual determinant-one unitary group. -/
def singleSign (k j : Fin N) : ℂ := if j = k then -1 else 1

theorem singleSign_prod (k : Fin N) : ∏ j : Fin N, singleSign k j = -1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hrest : ∏ j ∈ (Finset.univ : Finset (Fin N)).erase k, singleSign k j = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [singleSign, (Finset.mem_erase.mp hj).1]
  rw [hrest]
  simp [singleSign]

theorem singleSign_unitary (k : Fin N) : Matrix.diagonal (singleSign k) ∈
    Matrix.unitaryGroup (Fin N) ℂ := by
  apply Matrix.diagonal_mem_unitary.mpr
  rw [Unitary.mem_iff]
  constructor <;> ext j <;> by_cases hj : j = k <;> simp [singleSign, hj]

def signedSwap (i k : Fin N) (hik : i ≠ k) : SUN N :=
  ⟨Matrix.diagonal (singleSign k) * Matrix.swap ℂ i k, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    apply mul_mem (singleSign_unitary k)
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_swap, Matrix.swap_mul_self],
    by
      rw [Matrix.det_mul, Matrix.det_diagonal, singleSign_prod]
      simp [Matrix.swap, Equiv.Perm.sign_swap hik]⟩⟩

theorem signedSwap_mul_entry (i k : Fin N) (hik : i ≠ k) (U : SUN N) (j : Fin N) :
    ((signedSwap i k hik) * U).val i j = U.val k j := by
  change (Matrix.diagonal (singleSign k) * Matrix.swap ℂ i k * U.val) i j = _
  rw [mul_assoc, Matrix.diagonal_mul, Matrix.swap_mul_apply_left]
  simp [singleSign, hik]

theorem column_normSq (U : SUN N) (j : Fin N) :
    ∑ i : Fin N, ‖U.val i j‖ ^ 2 = 1 := by
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property.1
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (A j j).re) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.star_def] at h
  simp_rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.one_re] at h
  exact h

theorem entry_normSq_mean (hN : 0 < N) (i j : Fin N) :
    ∫ U : SUN N, ‖U.val i j‖ ^ 2 ∂sunHaar N = 1 / (N : ℝ) := by
  classical
  let v (k : Fin N) : ℝ := ∫ U : SUN N, ‖U.val k j‖ ^ 2 ∂sunHaar N
  have heq (k : Fin N) : v k = v i := by
    by_cases h : i = k
    · simp [h]
    · have hh := integral_mul_left_eq_self (μ := sunHaar N)
        (fun U : SUN N => ‖U.val i j‖ ^ 2) (signedSwap i k h)
      simpa only [signedSwap_mul_entry, v] using hh
  have hsum : ∑ k : Fin N, v k = 1 := by
    dsimp [v]
    have hi (k : Fin N) : Integrable (fun U : SUN N => ‖U.val k j‖ ^ 2) (sunHaar N) := cint ((continuous_entry k j).norm.pow 2)
    rw [← integral_finsetSum _ (fun k _ => hi k)]
    simp_rw [column_normSq]
    simp [integral_const,probReal_univ]
  rw [show (∑ k : Fin N, v k) = (N : ℝ) * v i by simp [heq]] at hsum
  change v i = _
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply (eq_div_iff (ne_of_gt hn)).mpr
  linarith

theorem entry_reSq_mean (hN : 2 ≤ N) (i j : Fin N) :
    ∫ U : SUN N, (U.val i j).re ^ 2 ∂sunHaar N = 1 / (2 * (N : ℝ)) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨k, hk⟩ := exists_ne i
  have hphase := integral_mul_left_eq_self (μ := sunHaar N)
    (fun U : SUN N => (U.val i j).re ^ 2) (rowPhase i k (Ne.symm hk))
  simp only [rowPhase_mul_entry, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, neg_sq] at hphase
  have hsum : (∫ U : SUN N, (U.val i j).re ^ 2 ∂sunHaar N) +
      (∫ U : SUN N, (U.val i j).im ^ 2 ∂sunHaar N) = 1 / (N : ℝ) := by
    rw [← integral_add (f := fun U => (U.val i j).re ^ 2)
      (g := fun U => (U.val i j).im ^ 2)
      (cint ((continuous_re_entry i j).pow 2)) (cint ((continuous_im_entry i j).pow 2))]
    have hfun : (fun U : SUN N => (U.val i j).re ^ 2 + (U.val i j).im ^ 2) =
        fun U => ‖U.val i j‖ ^ 2 := by funext U; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hfun, entry_normSq_mean (by omega)]
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply (eq_div_iff (by positivity : 2*(N:ℝ) ≠ 0)).mpr
  have hh := (eq_div_iff (ne_of_gt hn)).mp hsum
  nlinarith

theorem rowFlip_other_entry (i k l : Fin N) (hik : i ≠ k) (hli : l ≠ i) (hlk : l ≠ k)
    (U : SUN N) (j : Fin N) :
    ((rowFlip i k hik)*U).val l j = U.val l j := by
  change (Matrix.diagonal (rowSigns i k)*U.val) l j = _
  rw [Matrix.diagonal_mul]
  simp [rowSigns,hli,hlk]

theorem diag_re_cross_mean_zero (hN : 3 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    ∫ U : SUN N, (U.val i i).re * (U.val j j).re ∂sunHaar N = 0 := by
  classical
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ {i,j} := by
      intro k _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hk : k = i
      · exact Or.inl hk
      · exact Or.inr (h k hk)
    have hh := Finset.card_le_card hsub
    simp [hij] at hh
    omega
  have h := integral_mul_left_eq_self (μ := sunHaar N)
    (fun U : SUN N => (U.val i i).re * (U.val j j).re)
    (rowFlip i k (Ne.symm hki))
  simp only [rowFlip_mul_entry, rowFlip_other_entry i k j (Ne.symm hki) (Ne.symm hij) (Ne.symm hkj),
    Complex.neg_re, neg_mul, integral_neg] at h
  linarith

/-- Exact Haar variance of the normalized real fundamental trace for N≥3.
It is the genuine one-link variance, hence also the four-link plaquette
variance under independent product Haar. -/
theorem trace_reSq_mean_ge_three (hN : 3 ≤ N) :
    ∫ U : SUN N, normTrace U ^ 2 ∂sunHaar N = 1 / (2 * (N : ℝ)^2) := by
  classical
  unfold normTrace Matrix.trace
  simp only [Complex.re_sum]
  change (∫ U : SUN N, ((∑ i : Fin N, (U.val i i).re) / (N:ℝ))^2 ∂sunHaar N) = _
  simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
  have hfun : (fun U : SUN N => (∑ i : Fin N, (U.val i i).re)^2) =
      fun U => ∑ i : Fin N, ∑ j : Fin N, (U.val i i).re * (U.val j j).re := by
    funext U
    rw [pow_two, Finset.sum_mul_sum]
  rw [hfun]
  have hi (i j : Fin N) : Integrable (fun U : SUN N => (U.val i i).re * (U.val j j).re) (sunHaar N) :=
    cint ((continuous_re_entry i i).mul (continuous_re_entry j j))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  have hsum (i : Fin N) : (∑ j : Fin N, ∫ U : SUN N, (U.val i i).re*(U.val j j).re ∂sunHaar N) =
      1/(2*(N:ℝ)) := by
    rw [Finset.sum_eq_single i]
    · simpa only [← pow_two] using entry_reSq_mean (N := N) (by omega) i i
    · intro j _ hj
      exact diag_re_cross_mean_zero hN i j (Ne.symm hj)
    · simp
  simp_rw [hsum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

/-- For determinant-one two-by-two unitaries the conjugate diagonal entries
are forced by the exact adjugate identity. -/
theorem su2_diagonal_re (U : SUN 2) : (U.val 0 0).re = (U.val 1 1).re := by
  have ha : U.val.adjugate * U.val = 1 := by rw [Matrix.adjugate_mul, determinant_eq, one_smul]
  have hb : U.val.adjugate = U.valᴴ := by
    calc
      _ = U.val.adjugate * (U.val * U.valᴴ) := by rw [unitary_eq, mul_one]
      _ = U.valᴴ := by rw [← mul_assoc, ha, one_mul]
  have hc := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) hb
  rw [Matrix.adjugate_fin_two] at hc
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using hc.symm

theorem su2_normTrace_eq (U : SUN 2) : normTrace U = (U.val 0 0).re := by
  unfold normTrace Matrix.trace
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Complex.add_re, Nat.cast_ofNat]
  rw [← su2_diagonal_re U]
  ring

theorem trace_reSq_mean_two :
    ∫ U : SUN 2, normTrace U ^ 2 ∂sunHaar 2 = 1/4 := by
  simp_rw [su2_normTrace_eq]
  rw [entry_reSq_mean (N := 2) (by decide)]; norm_num

/-- Exact ordinary Haar variance for every nontrivial SU(N), with the
exceptional quaternionic fundamental representation at N=2 included. -/
theorem trace_reSq_mean (hN : 2 ≤ N) :
    ∫ U : SUN N, normTrace U ^ 2 ∂sunHaar N =
      if N = 2 then 1/4 else 1/(2*(N:ℝ)^2) := by
  by_cases h : N = 2
  · subst N
    simpa using trace_reSq_mean_two
  · rw [ite_eq_right h]
    exact trace_reSq_mean_ge_three (by omega)

theorem trace_reSq_staple (hN : 2 ≤ N) (s : SUN N) :
    ∫ U : SUN N, normTrace (s*U)^2 ∂sunHaar N =
      if N = 2 then 1/4 else 1/(2*(N:ℝ)^2) := by
  rw [integral_mul_left_eq_self (μ := sunHaar N) (fun U : SUN N => normTrace U ^ 2) s,
    trace_reSq_mean hN]


end SUNRigidity
end YMMassGap
