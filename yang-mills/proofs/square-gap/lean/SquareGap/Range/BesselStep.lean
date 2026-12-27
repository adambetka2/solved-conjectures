module

public import SquareGap.Range.WilsonSeries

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

open Set

lemma upper_on_ray {f : ℝ → ℝ} {M : ℝ}
    (h : ContinuousOn f (Ici 0)) (h0 : f 0 ≤ M)
    (d : ∀ t : ℝ, 0 < t → M < f t → ∃ z, HasDerivAt f z t ∧ z < 0)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ M := by
  by_contra! p
  obtain ⟨s,hs,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (h.mono Icc_subset_Ici_self)
  have he : M < f s := p.trans_le (hh (right_mem_Icc.mpr ht))
  have sp : 0 < s := hs.1.lt_of_ne (by rintro rfl; exact he.not_ge h0)
  obtain ⟨z,hz,hneg⟩ := d s sp he
  apply hneg.not_ge
  refine ge_of_tendsto hz.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr sp)] with a ha
  have v : s+a ∈ Icc 0 t := ⟨by linarith [ha.1],by linarith [ha.2,hs.2]⟩
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ha.2.le) (sub_nonpos.mpr (hh v))

def step (n : ℕ) (b : ℝ) : ℝ := su2BesselI (n+2) b / su2BesselI (n+1) b

variable {b : ℝ}

lemma step_zero (n : ℕ) : step n 0 = 0 := by
  simp [step,su2BesselI_at_zero]

lemma step_pos (n : ℕ) (hb : 0 < b) : 0 < step n b :=
  div_pos (su2BesselI_pos _ hb) (su2BesselI_pos _ hb)

lemma step_nn (n : ℕ) (hb : 0 ≤ b) : 0 ≤ step n b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,step_zero]
  exact (step_pos n h).le

lemma step_linear (n : ℕ) (hb : 0 < b) : step n b < b / (2 * ((n : ℝ) + 2)) := by
  have r := su2BesselI_sub_eq_mul hb.ne' (n+1)
  push_cast at r
  have p := su2BesselI_pos (n+1+2) hb
  rw [div_mul_eq_mul_div,eq_div_iff hb.ne'] at r
  unfold step
  rw [div_lt_div_iff₀ (su2BesselI_pos _ hb) (by positivity)]
  linear_combination -r + (mul_pos hb p)

lemma step_diff (n : ℕ) (hb : 0 < b) :
    HasDerivAt (step n)
      (1 - step n b ^ 2 - (2 * (n : ℝ) + 3) / b * step n b) b := by
  have a : HasDerivAt (su2BesselI (n+1))
      (su2BesselI (n+2) b + ((n : ℝ) + 1) / b * su2BesselI (n+1) b) b := by
    have d := su2BesselI_hasDerivAt (n+1) b
    dsimp only at d
    refine d.congr_deriv ?_
    linear_combination su2BesselI_sub_eq_mul hb.ne' n / 2
  have c : HasDerivAt (su2BesselI (n+2))
      (su2BesselI (n+1) b - ((n : ℝ) + 2) / b * su2BesselI (n+2) b) b := by
    have d := su2BesselI_hasDerivAt (n+1+1) b
    dsimp only at d
    refine d.congr_deriv ?_
    have r := su2BesselI_sub_eq_mul hb.ne' (n+1)
    push_cast at r
    linear_combination -r / 2
  have p := su2BesselI_pos (n+1) hb
  refine (c.div a p.ne').congr_deriv ?_
  unfold step
  field_simp
  ring

lemma step_cont (n : ℕ) : ContinuousOn (step n) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · subst t
    unfold ContinuousWithinAt
    rw [step_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun a => a) nhdsWithin_le_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using step_nn n hx
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases (show 0 ≤ x from hx).eq_or_lt with h|h
      · rw [← h,step_zero]
      exact (step_linear n h).le.trans (div_le_self h.le (by linarith [(Nat.cast_nonneg (α := ℝ) n)]))
  exact (step_diff n h).continuousAt.continuousWithinAt

end Results.YMSquareBound.Range.Ball
