module

public import SquareGap.LogPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.NonabelianRigidity
open Results.YMLiteral4DSU2

namespace Results.YMSquareBound.Range

def highMean (s : ℝ) : ℝ := (s ^ 2 + 240 * s + 5760) / (24 * (s ^ 2 + 80 * s + 960))

def lowMean (s : ℝ) : ℝ := 16 * (s + 30) / (s ^ 2 + 144 * s + 1920)

def drift (r m : ℝ) : ℝ := 1 - m ^ 2 - 3 * m / r

lemma no_rise {f : ℝ → ℝ} (hf : Continuous f) (zero : f 0 ≤ 0)
    (step : ∀ x, 0 < x → 0 < f x → ∃ d : ℝ, HasDerivAt f d x ∧ d < 0)
    {r : ℝ} (hr : 0 ≤ r) : f r ≤ 0 := by
  by_contra! h
  obtain ⟨x, hx, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) hf.continuousOn
  have pos : 0 < f x := h.trans_le (top (right_mem_Icc.mpr hr))
  have xp : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact pos.not_ge zero)
  obtain ⟨d, hd, dn⟩ := step x xp pos
  have s := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE x)).eventually (gt_mem_nhds dn)
  obtain ⟨y, hy, hy'⟩ := (s.and (Ioo_mem_nhdsLT xp)).exists
  have neg : slope f x y < 0 := hy
  rw [slope_def_field] at neg
  have dom : f y ≤ f x := top (show y ∈ Icc 0 r from ⟨hy'.1.le, hy'.2.le.trans hx.2⟩)
  exact neg.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr dom) (sub_nonpos.mpr hy'.2.le))

lemma drift_anti {r m n : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (hmn : m ≤ n) : drift r n ≤ drift r m := by
  unfold drift
  exact sub_le_sub (sub_le_sub_left (pow_le_pow_left₀ hm hmn 2) 1) (by gcongr)

lemma mean_smooth : Continuous su2Mean := by
  rw [funext su2Mean_eq_su2MeanCos]
  exact continuous_su2MeanCos

lemma mean_eq_zero : su2Mean 0 = 0 := by rw [su2Mean_eq_su2MeanCos, su2MeanCos_zero]

lemma mean_drift {r : ℝ} (hr : 0 < r) : HasDerivAt su2Mean (drift r (su2Mean r)) r := by
  have h := su2Mean_hasDerivAt_riccati hr
  rw [drift, ← h.2]
  exact h.1

lemma upper_drift {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => x * highMean (x ^ 2))
      (drift r (r * highMean (r ^ 2)) + r ^ 10 / (576 * (r ^ 4 + 80 * r ^ 2 + 960) ^ 2)) r := by
  have d := hasDerivAt_id' r
  have s := d.pow 2
  have p := ((s.pow 2).add (s.const_mul 240)).add_const 5760
  have q := (((s.pow 2).add (s.const_mul 80)).add_const 960).const_mul 24
  unfold highMean drift
  convert d.mul (p.div q (by dsimp; positivity)) using 1
  dsimp
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
  field_simp
  ring

lemma lower_drift {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => x * lowMean (x ^ 2))
      (drift r (r * lowMean (r ^ 2)) - r ^ 8 / (r ^ 4 + 144 * r ^ 2 + 1920) ^ 2) r := by
  have d := hasDerivAt_id' r
  have s := d.pow 2
  have p := (s.add_const 30).const_mul 16
  have q := ((s.pow 2).add (s.const_mul 144)).add_const 1920
  unfold lowMean drift
  convert d.mul (p.div q (by dsimp; positivity)) using 1
  dsimp
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
  field_simp
  ring

theorem mean_bounds {r : ℝ} (hr : 0 ≤ r) :
    r * lowMean (r ^ 2) ≤ su2Mean r ∧ su2Mean r ≤ r * highMean (r ^ 2) := by
  constructor
  · apply sub_nonpos.mp
    refine no_rise (f := fun x => x * lowMean (x ^ 2) - su2Mean x) (Continuous.sub ?_ mean_smooth)
      (by simp [mean_eq_zero]) ?_ hr
    · unfold lowMean
      fun_prop (disch := intro x; positivity)
    intro x hx h
    have comp := drift_anti hx (mean_nonneg hx) (sub_pos.mp h).le
    exact ⟨_, (lower_drift hx).sub (mean_drift hx),
      sub_neg.mpr ((sub_lt_self _ (by positivity)).trans_le comp)⟩
  · apply sub_nonpos.mp
    refine no_rise (f := fun x => su2Mean x - x * highMean (x ^ 2)) (mean_smooth.sub ?_)
      (by simp [mean_eq_zero]) ?_ hr
    · unfold highMean
      fun_prop (disch := intro x; positivity)
    intro x hx h
    have comp := drift_anti hx (by unfold highMean; positivity) (sub_pos.mp h).le
    exact ⟨_, (mean_drift hx).sub (upper_drift hx),
      sub_neg.mpr (comp.trans_lt (lt_add_of_pos_right _ (by positivity)))⟩

end Results.YMSquareBound.Range
