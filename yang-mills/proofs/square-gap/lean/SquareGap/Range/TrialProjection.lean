module

public import SquareGap.Range.CenteredRows

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
variable {f : Site → ℝ} {β : ℝ}

lemma quadratic (hβ : 0 ≤ β) (v : Space) :
    ⟪v, T β v⟫ ≤ top β * ‖v‖ ^ 2 := by
  let w := wilsonVac 4 4 4 β
  let a := ⟪v,w⟫
  have hw : ⟪w,w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, wilsonVac_norm]; norm_num
  have hw' : T β w = top β • w := wilsonTransferCLM_vac 4 4 4 β
  have h : ⟪v - a • w, w⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hw, mul_one]
    exact sub_self _
  have b : ⟪w,T β v⟫ = top β * ⟪v,w⟫ := by
    rw [← wilsonTransferCLM_symm, wilsonTransferCLM_vac, real_inner_smul_left, real_inner_comm]
  have e : ⟪v-a • w,T β (v-a • w)⟫ ≤ top β * ‖v-a • w‖^2 := by
    simpa only [mul_one] using wilsonTransferCLM_quad_le_of_exc_le 4 4 4 hβ
      (fun i => (wilsonExcRatio_mem_Icc _ _ _ hβ i).2) h
  rw [← real_inner_self_eq_norm_sq]
  simp only [← real_inner_self_eq_norm_sq, map_sub, map_smul, hw',
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hw, b, real_inner_comm w v] at e
  linarith only [e]

lemma moments (hβ : 0 ≤ β) (v : Space) :
    ‖T β v‖ ^ 2 ≤ top β * ⟪v,T β v⟫ := by
  let w := T β v
  have h : ∀ t : ℝ, 0 ≤ ⟪v,T β v⟫ * (t*t) + (2 * ‖w‖ ^ 2) * t + ⟪w,T β w⟫ := by
    intro t
    have hu : 0 ≤ ⟪t • v + w,T β (t • v + w)⟫ := wilsonTransferCLM_nonneg 4 4 4 hβ _
    have h1 : ⟪w,T β v⟫ = ‖w‖^2 := real_inner_self_eq_norm_sq w
    have h2 : ⟪v,T β w⟫ = ‖w‖^2 := by rw [← wilsonTransferCLM_symm]; exact real_inner_self_eq_norm_sq w
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h1, h2] at hu
    linarith only [hu]
  have p := discrim_le_zero h
  unfold discrim at p
  have hq : 0 ≤ ⟪v,T β v⟫ := wilsonTransferCLM_nonneg 4 4 4 hβ v
  rcases (sq_nonneg ‖w‖).eq_or_lt with he|hp
  · rw [show ‖T β v‖ ^ 2 = 0 from he.symm]
    exact mul_nonneg (wilsonTopEig_pos _ _ _ β).le hq
  apply (mul_le_mul_iff_right₀ hp).mp
  change ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ _
  linarith only [p, mul_le_mul_of_nonneg_left (quadratic hβ w) hq]

lemma vector (β : ℝ) (hf : Continuous f) :
    T β (toLpCont (μ := ν) f hf) = toLpCont (act β f) (cont β hf) := by
  rw [T, wilsonTransferCLM, kernelCLM_apply]
  congr 1
  exact act_eq β hf

lemma trial_le (hβ : 0 ≤ β) (hf : Continuous f) (hn : (∫ x, f x ^ 2 ∂ν) = 1) :
    0 ≤ moment β f ∧ moment β f ≤ top β := by
  let v : Space := toLpCont f hf
  have hv : ‖v‖^2 = 1 := (norm_sq_toLpCont f hf).trans hn
  change 0 ≤ ∫ x, f x * act β f x ∂ν ∧ (∫ x, f x * act β f x ∂ν) ≤ top β
  rw [← form_eq β hf hf]
  exact ⟨wilsonTransferCLM_nonneg _ _ _ hβ v, (quadratic hβ v).trans (by rw [hv,mul_one])⟩

theorem compression : Compression := by
  intro β hβ f hf hn
  have hb : (∫ x, (act β f x)^2 ∂ν) ≤ top β * moment β f := by
    have h := moments hβ (toLpCont f hf)
    rw [form_eq β hf hf,vector β hf,norm_sq_toLpCont] at h
    exact h
  have hc : moment β (act β f) ≤ top β * (∫ x, (act β f x)^2 ∂ν) := by
    have h := quadratic hβ (toLpCont (act β f) (cont β hf))
    rw [form_eq β (cont β hf) (cont β hf),norm_sq_toLpCont] at h
    exact h
  have hd := sub_nonneg.mpr (trial_le hβ hf hn).2
  rw [identity β f hf hn]
  change wilsonPartitionRect 4 4 4 3 β - top β ^ 3 ≤ _
  linarith only [hc, mul_le_mul_of_nonneg_left hb hd, pow_nonneg hd 3]

lemma fourth_log (hβ : 0 ≤ β) :
    4 * log (top β) ≤ log (wilsonPartitionRect 4 4 4 4 β) := by
  have h := wilsonPartitionRect_hasSum_exc 4 4 4 (show 2 ≤ 4 by decide) hβ
  have hh := h.nonneg (fun i => pow_nonneg (wilsonExcRatio_mem_Icc _ _ _ hβ i).1 4)
  have he := one_le_exp_iff.mp (sub_nonneg.mp hh)
  norm_num at he
  exact he

lemma trial_start (hβ : 0 ≤ β) (hf : Continuous f) (hn : (∫ x, f x ^ 2 ∂ν) = 1)
    (hs : cost β f ≤ 3/1000 * (moment β f)^3) : adjacentFold 1 β ≤ 3/250 := by
  have hp : 0 < top β := wilsonTopEig_pos 4 4 4 β
  have h := trial_le hβ hf hn
  have hz : wilsonPartitionRect 4 4 4 3 β ≤ (1003/1000) * top β ^ 3 := by
    have hc := compression hβ f hf hn
    change wilsonPartitionRect 4 4 4 3 β - top β ^ 3 ≤ cost β f at hc
    linarith only [hc,hs,pow_le_pow_left₀ h.1 h.2 3]
  have hl := log_le_log (wilsonPartitionRect_pos _ _ _ _ β) hz
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at hl
  change 4 * log (wilsonPartitionRect 4 4 4 3 β) - 3 * log (wilsonPartitionRect 4 4 4 4 β) ≤ _
  linarith only [hl, fourth_log hβ, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1003/1000)]

theorem trial_gap : TrialGap := by
  intro β a hβ ha f hf hn hs
  obtain ⟨m,hm,h⟩ := adjacent_gap hβ ha (trial_start hβ hf hn hs)
  exact ⟨m,hm,fun n h' => h n (by simpa using h')⟩

end Results.YMSquareBound.Range.Cubic
