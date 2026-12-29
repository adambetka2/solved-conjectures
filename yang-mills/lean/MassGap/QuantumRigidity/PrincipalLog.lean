module

public import MassGap.QuantumRigidity.SUNLie
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Matrix
open scoped Matrix
open Metric Topology Complex Real
namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

open scoped Matrix.Norms.Frobenius in
def frobNorm (A : Mat N) : ℝ := ‖A‖
open scoped Matrix.Norms.L2Operator in
def opNorm (A : Mat N) : ℝ := ‖A‖

section Op
open scoped Matrix.Norms.L2Operator

def asUnitary (U : SUN N) : unitary (Mat N) := ⟨U.val,U.property.1⟩

def principalSkew (U : SUN N) : Mat N :=
  Complex.I • (Unitary.argSelfAdjoint (asUnitary U)).val

theorem principalSkew_skew (U : SUN N) :
    (principalSkew U)ᴴ = -(principalSkew U) := by
  unfold principalSkew
  have h : (Unitary.argSelfAdjoint (asUnitary U)).valᴴ =
      (Unitary.argSelfAdjoint (asUnitary U)).val :=
    (Unitary.argSelfAdjoint (asUnitary U)).property
  rw [Matrix.conjTranspose_smul,h,Complex.star_def,Complex.conj_I,neg_smul]

theorem principalSkew_exp (U : SUN N) (h : ‖U.val-1‖ < 2) :
    NormedSpace.exp (principalSkew U) = U.val := by
  have hh := expUnitary_argSelfAdjoint (u := asUnitary U) h
  exact congrArg Subtype.val hh

theorem principalSkew_norm (U : SUN N) (h : ‖U.val-1‖ < 2) :
    ‖principalSkew U‖ = Real.arccos (1-‖U.val-1‖^2/2) := by
  unfold principalSkew
  rw [norm_smul,Complex.norm_I,one_mul]
  exact Unitary.norm_argSelfAdjoint (u := asUnitary U) h

theorem norm_trace_op_le (A : Mat N) : ‖A.trace‖ ≤ (N:ℝ)*‖A‖ := by
  calc
    _ ≤ ∑ i : Fin N, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin N, ‖A‖ := Finset.sum_le_sum (fun i _ => Matrix.norm_apply_le_l2_opNorm A i i)
    _ = _ := by simp

theorem small_trace_of_det_one (U : SUN N) (hN : 0 < N) (h : ‖U.val-1‖ < 2)
    (hx : ‖principalSkew U‖ < 2*Real.pi/(N:ℝ)) :
    (principalSkew U).trace = 0 := by
  have hdet := det_exp_skew (principalSkew U) (principalSkew_skew U)
  rw [principalSkew_exp U h, determinant_eq U] at hdet
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hdet.symm
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hc : ‖(principalSkew U).trace‖ < 2*Real.pi := by
    refine (norm_trace_op_le _).trans_lt ?_
    have hmul := mul_lt_mul_of_pos_left hx hn
    rw [mul_div_cancel₀ _ (ne_of_gt hn)] at hmul
    exact hmul
  by_contra ht
  have hne : m ≠ 0 := by intro hz; apply ht; simp [hm,hz]
  have hi : (1:ℝ) ≤ |(m:ℝ)| := by
    have hh : (1:ℤ) ≤ |m| := by
      by_cases hz : 0 ≤ m
      · rw [abs_of_nonneg hz]; omega
      · rw [abs_of_nonpos (by omega : m ≤ 0)]; omega
    exact_mod_cast hh
  rw [hm,norm_mul,norm_mul,norm_mul,Complex.norm_intCast,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one] at hc
  nlinarith [Real.pi_pos]

theorem sun_small_log_op (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : SUN N, ‖U.val-1‖ < δ →
      ∃ X : sunLieAlgebra N, ‖X.val‖ < ε ∧ lieFlow X 1 = U := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  let r := min ε (2*Real.pi/(N:ℝ))
  have hr : 0 < r := lt_min hε (by positivity)
  have hc : ContinuousAt (fun x : ℝ => Real.arccos (1-x^2/2)) 0 :=
    (Real.continuous_arccos.comp (continuous_const.sub ((continuous_id.pow 2).div_const 2))).continuousAt
  obtain ⟨δ,hδ,hctrl⟩ := Metric.continuousAt_iff.mp hc r hr
  refine ⟨min δ 2,lt_min hδ (by norm_num),?_⟩
  intro U hU
  have h2 := hU.trans_le (min_le_right _ _)
  have hδ' := hU.trans_le (min_le_left _ _)
  have hsmall := hctrl (show dist ‖U.val-1‖ 0 < δ by simpa [dist_zero_right] using hδ')
  have hz : Real.arccos (1-(0:ℝ)^2/2)=0 := by simp
  rw [hz,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (Real.arccos_nonneg _)] at hsmall
  have hx : ‖principalSkew U‖ < r := by rw [principalSkew_norm U h2]; exact hsmall
  let X : sunLieAlgebra N := ⟨principalSkew U,principalSkew_skew U,
    small_trace_of_det_one U hN h2 (hx.trans_le (min_le_right _ _))⟩
  refine ⟨X,hx.trans_le (min_le_left _ _),?_⟩
  apply Subtype.ext
  change NormedSpace.exp ((1:ℝ) • X.val) = U.val
  rw [one_smul]
  exact principalSkew_exp U h2

end Op

theorem sun_small_log (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : SUN N, frobNorm (U.val-1) < δ →
      ∃ X : sunLieAlgebra N, frobNorm X.val < ε ∧ lieFlow X 1 = U := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hroot : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hn
  obtain ⟨δ,hδ,hlog⟩ := sun_small_log_op (N := N) hN (show 0<ε/Real.sqrt (N:ℝ) by positivity)
  refine ⟨δ,hδ,?_⟩
  intro U hU
  have hop : opNorm (U.val-1) < δ := (Matrix.l2_opNorm_le_frobenius_norm _).trans_lt hU
  obtain ⟨X,hX,hXe⟩ := hlog U hop
  refine ⟨X,?_,hXe⟩
  have hf : frobNorm X.val ≤ Real.sqrt (N:ℝ)*opNorm X.val := by
    simpa [frobNorm,opNorm] using Matrix.frobenius_norm_le_sqrt_min_card_mul_l2_opNorm X.val
  refine hf.trans_lt ?_
  have hmul := mul_lt_mul_of_pos_left hX hroot
  rw [mul_div_cancel₀ _ hroot.ne'] at hmul
  exact hmul

end SUNRigidity
end YMMassGap
