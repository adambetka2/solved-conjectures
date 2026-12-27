module

public import MassGap.QuantumRigidity.SUNLie
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal
open MeasureTheory Set Matrix

namespace YMMassGap
namespace SUNRigidity

variable {N : ℕ}

theorem left_unitary_norm (a : SUN N) (A : Mat N) :
    ‖a.val * A‖ = ‖A‖ := by
  have h : ‖a.val * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ((a.val * A)ᴴ * (a.val * A)).trace.re = (Aᴴ * A).trace.re
    rw [Matrix.conjTranspose_mul, mul_assoc Aᴴ, ← mul_assoc a.valᴴ,
      show a.valᴴ * a.val = 1 from Matrix.mem_unitaryGroup_iff'.mp a.property.1, one_mul]
  nlinarith [norm_nonneg (a.val * A), norm_nonneg A]

def matrixCap (N : ℕ) (R : ℝ) : Set (SUN N) := {u | ‖u.val - 1‖ < R}

def matrixBall (a : SUN N) (R : ℝ) : Set (SUN N) := {u | ‖u.val - a.val‖ < R}

theorem matrixBall_measure (a : SUN N) (R : ℝ) :
    sunHaar N (matrixBall a R) = sunHaar N (matrixCap N R) := by
  have heq : (fun u : SUN N => a*u) ⁻¹' matrixBall a R = matrixCap N R := by
    ext u
    change ‖a.val * u.val - a.val‖ < R ↔ ‖u.val - 1‖ < R
    rw [show a.val * u.val - a.val = a.val * (u.val - 1) by rw [mul_sub, mul_one],
      left_unitary_norm]
  rw [← heq, measure_preimage_mul]

theorem matrixCap_open (R : ℝ) : IsOpen (matrixCap N R) := by
  exact isOpen_lt ((continuous_subtypeVal.sub continuous_const).norm) continuous_const

theorem matrixCap_pos {R : ℝ} (hR : 0 < R) : 0 < sunHaar N (matrixCap N R) := by
  exact (matrixCap_open (N := N) R).measure_pos (sunHaar N)
    ⟨1, by simpa [matrixCap] using hR⟩

/-- Uniform doubling of genuine Haar caps in the ambient Frobenius metric.
The proof uses a single finite cover of the unit ball in the finite-dimensional
matrix space, rescaled to each radius. It uses no manifold chart, no assumed
volume asymptotics, and no spectral assumption. -/
theorem matrixCap_doubling (N : ℕ) :
    ∃ C : ℕ, ∀ R : ℝ, 0 < R →
      sunHaar N (matrixCap N R) ≤ (C : ℝ≥0∞) * sunHaar N (matrixCap N (R/2)) := by
  classical
  have hc : IsCompact (Metric.closedBall (0 : Mat N) 1) := isCompact_closedBall _ _
  obtain ⟨T, _, hTf, hcover⟩ := hc.finite_cover_balls (show (0 : ℝ) < 1/4 by norm_num)
  let F := hTf.toFinset
  refine ⟨F.card, ?_⟩
  intro R hR
  let scale : SUN N → Mat N := fun u => R⁻¹ • (u.val - 1)
  let pick : Mat N → SUN N := fun c =>
    if h : ∃ u : SUN N, scale u ∈ Metric.ball c (1/4) then Classical.choose h else 1
  have hscale (u : SUN N) (hu : u ∈ matrixCap N R) :
      scale u ∈ Metric.closedBall (0 : Mat N) 1 := by
    change ‖u.val - 1‖ < R at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖R⁻¹ • (u.val-1)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hR).2 (by linarith)
  have hsub : matrixCap N R ⊆ ⋃ c ∈ F, matrixBall (pick c) (R/2) := by
    intro u hu
    obtain ⟨c, hc, huc⟩ := Set.mem_iUnion₂.mp (hcover (hscale u hu))
    have hcF : c ∈ F := hTf.mem_toFinset.mpr hc
    have hex : ∃ v : SUN N, scale v ∈ Metric.ball c (1/4) := ⟨u, huc⟩
    have hpc : scale (pick c) ∈ Metric.ball c (1/4) := by
      simp only [pick, dite_eq_left hex]
      exact Classical.choose_spec hex
    have hdist : ‖scale u - scale (pick c)‖ < (1:ℝ)/2 := by
      rw [← dist_eq_norm]
      have htri := dist_triangle (scale u) c (scale (pick c))
      rw [Metric.mem_ball] at huc hpc
      rw [dist_comm c] at htri
      linarith
    have hsc : scale u - scale (pick c) = R⁻¹ • (u.val - (pick c).val) := by
      change R⁻¹ • (u.val-1) - R⁻¹ • ((pick c).val-1) = _
      rw [← smul_sub]
      congr 1
      abel
    rw [hsc, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div] at hdist
    apply Set.mem_iUnion₂.mpr
    refine ⟨c, hcF, ?_⟩
    change ‖u.val - (pick c).val‖ < R/2
    have := (div_lt_iff₀ hR).mp hdist
    linarith
  calc
    _ ≤ sunHaar N (⋃ c ∈ F, matrixBall (pick c) (R/2)) := measure_mono hsub
    _ ≤ ∑ c ∈ F, sunHaar N (matrixBall (pick c) (R/2)) :=
      measure_biUnion_finset_le _ _
    _ = _ := by simp [matrixBall_measure]

end SUNRigidity
end YMMassGap
