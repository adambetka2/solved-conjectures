module

public import MassGap.QuantumRigidity.PathBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Matrix Real Topology
open scoped Matrix
namespace YMMassGap
namespace SUNRigidity
variable {N : ℕ}

theorem arccos_chord_le {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) :
    Real.arccos (1-r^2/2) ≤ Real.pi/2*r := by
  let θ := Real.arccos (1-r^2/2)
  have ht0 : 0 ≤ θ := Real.arccos_nonneg _
  have ht1 : θ ≤ Real.pi := Real.arccos_le_pi _
  have hc : Real.cos θ = 1-r^2/2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hc' : Real.cos θ = 1-2*(Real.sin (θ/2))^2 := by
    nth_rw 1 [show θ = 2*(θ/2) by ring]
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hs0 : 0 ≤ Real.sin (θ/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs : Real.sin (θ/2) = r/2 := by nlinarith [sq_nonneg (Real.sin (θ/2)-r/2)]
  have h := Real.mul_le_sin (show 0 ≤ θ/2 by linarith) (show θ/2 ≤ Real.pi/2 by linarith)
  rw [hs] at h
  have hmul := mul_le_mul_of_nonneg_right h Real.pi_pos.le
  have heq : 2 / Real.pi * (θ/2)*Real.pi = θ := by field_simp [Real.pi_ne_zero]
  rw [heq] at hmul
  change θ ≤ Real.pi/2*r
  linarith

section Op
open scoped Matrix.Norms.L2Operator

theorem sun_log_linear_op (hN : 0 < N) (U : SUN N)
    (hu : ‖U.val-1‖ < 1/(N:ℝ)) :
    ∃ X : sunLieAlgebra N, ‖X.val‖ ≤ Real.pi/2*‖U.val-1‖ ∧ lieFlow X 1 = U := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 : ‖U.val-1‖ < 2 := hu.trans_le (by rw [div_le_iff₀ hn]; linarith)
  have hlog : ‖principalSkew U‖ ≤ Real.pi/2*‖U.val-1‖ := by
    rw [principalSkew_norm U h2]
    exact arccos_chord_le (norm_nonneg _) h2.le
  have htr : ‖principalSkew U‖ < 2*Real.pi/(N:ℝ) := by
    have hh := mul_lt_mul_of_pos_left hu (show 0 < Real.pi/2 by positivity)
    apply hlog.trans_lt
    apply hh.trans_le
    rw [le_div_iff₀ hn]
    field_simp
    linarith [Real.pi_pos]
  let X : sunLieAlgebra N := ⟨principalSkew U,principalSkew_skew U,small_trace_of_det_one U hN h2 htr⟩
  refine ⟨X,hlog,?_⟩
  apply Subtype.ext
  change NormedSpace.exp ((1:ℝ) • X.val) = U.val
  rw [one_smul]
  exact principalSkew_exp U h2

end Op

open scoped Matrix.Norms.Frobenius
theorem sun_log_linear (hN : 0 < N) (U : SUN N) (hu : ‖U.val-1‖ < 1/(N:ℝ)) :
    ∃ X : sunLieAlgebra N, ‖X.val‖ ≤ Real.sqrt (N:ℝ)*(Real.pi/2)*‖U.val-1‖ ∧ lieFlow X 1 = U := by
  have hop : opNorm (U.val-1) ≤ ‖U.val-1‖ := Matrix.l2_opNorm_le_frobenius_norm _
  obtain ⟨X,hX,hXe⟩ := sun_log_linear_op hN U (hop.trans_lt hu)
  refine ⟨X,?_,hXe⟩
  have hf : ‖X.val‖ ≤ Real.sqrt (N:ℝ)*opNorm X.val := by
    simpa [frobNorm,opNorm] using Matrix.frobenius_norm_le_sqrt_min_card_mul_l2_opNorm X.val
  calc
    _ ≤ _ := hf
    _ ≤ Real.sqrt (N:ℝ)*(Real.pi/2*opNorm (U.val-1)) := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (N:ℝ)*(Real.pi/2*‖U.val-1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hop (by positivity)) (Real.sqrt_nonneg _)
    _ = _ := by ring

end SUNRigidity
end YMMassGap
