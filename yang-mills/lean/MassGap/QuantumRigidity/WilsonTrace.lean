module

public import MassGap.QuantumRigidity.GramTrace
public import MassGap.QuantumRigidity.WilsonLocalTaylor
public import MassGap.ScaleAnomaly.ContinuumLogTwo

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Real Filter Topology YMMassGap.VolumeGap YMMassGap.WilsonLocalTaylor
open YMMassGap.Torus YMMassGap.ScaleAnomaly.ContinuumLog2Wiring

namespace YMMassGap.GramTrace

variable (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]

def features (β : ℝ) (d : ℕ) (i : LocalIndex a b c d) (x : SpaceRect a b c) :=
  Real.sqrt (localWeight a b c β d i) * localAvg a b c β d i x

def retention (β : ℝ) (d : ℕ) :=
  (1-localError β d) ^ Fintype.card (EdgeRect a b c)

def wilsonUpper (β : ℝ) (d s : ℕ) :=
  upper (spaceHaar a b c) (features a b c β d) (retention a b c β d) s

def wilsonDefect (β : ℝ) (s : ℕ) [NeZero s] :=
  2 * log (wilsonPartitionRect a b c s β) - log (wilsonPartitionRect a b c (2*s) β)

theorem wilson_cycle (β : ℝ) (s : ℕ) [NeZero s] :
    circle (spaceHaar a b c) (wilsonKernel a b c β) s = wilsonPartitionRect a b c s β := by
  have eq (m : ℕ) (x y : SpaceRect a b c) :
      iter (spaceHaar a b c) (wilsonKernel a b c β) m x y = wilsonKernelPow a b c β m x y := by
    induction m generalizing y with
    | zero => rfl
    | succ m ih =>
      have h := iter_add (μ := spaceHaar a b c) (continuous_wilsonKernel a b c β) m 0 x y
      rw [Nat.add_zero] at h
      rw [h, wilsonKernelPow]
      simp_rw [ih]
      rfl
  rw [wilsonPartitionRect_eq_kernel_trace]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  rw [circle_eq (continuous_wilsonKernel a b c β)]
  simp_rw [eq, Nat.succ_sub_one]

theorem features_kernel {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) (x y : SpaceRect a b c) :
    kernel (features a b c β d) x y = localKernel a b c β d x y := by
  rw [localKernel_expansion]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold features
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (localWeight_nonneg a b c hβ d i), mul_assoc]

theorem wilson_bounds {β : ℝ} (hβ : 0 ≤ β) {d : ℕ} (hd : localError β d < 1)
    (s : ℕ) [NeZero s] :
    wilsonDefect a b c β s ≤ wilsonUpper a b c β d s ∧
    wilsonUpper a b c β d s ≤ wilsonDefect a b c β s - 4*s*log (retention a b c β d) := by
  have hq : 0 < retention a b c β d := pow_pos (sub_pos.mpr hd) _
  have hf (i : LocalIndex a b c d) : Continuous (features a b c β d i) :=
    continuous_const.mul (continuous_localAvg a b c β d i)
  have h := defect_bounds (Z := circle (spaceHaar a b c) (wilsonKernel a b c β))
    (R := moment (spaceHaar a b c) (features a b c β d)) hq
    (fun j hj => by
      have : NeZero j := ⟨hj.ne'⟩
      rw [wilson_cycle]
      exact wilsonPartitionRect_pos _ _ _ _ _)
    (fun j hj => trace_bounds _ (continuous_wilsonKernel a b c β)
      (fun x y => (wilsonKernel_pos a b c β x y).le) hf hq
      (fun x y => by
        rw [features_kernel a b c hβ]
        exact kernel_sandwich a b c hβ d hd.le x y) hj)
    (NeZero.pos s)
  unfold defect at h
  rw [wilson_cycle, wilson_cycle] at h
  exact h

theorem wilson_precision {β : ℝ} (hβ : 0 ≤ β) {d : ℕ}
    (cut : 4 * exp 1 * β ≤ ((d+1 : ℕ) : ℝ)) (s : ℕ) [NeZero s] :
    localError β d < 1 ∧
    wilsonDefect a b c β s ≤ wilsonUpper a b c β d s ∧
    wilsonUpper a b c β d s ≤ wilsonDefect a b c β s +
      8 * s * (Fintype.card (EdgeRect a b c) : ℝ) * (1/2 : ℝ)^(d+1) := by
  have h := localError_half hβ d cut
  have hh : localError β d ≤ 1/2 :=
    h.trans (by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hd : localError β d < 1 := by linarith
  have hl : -log (1 - localError β d) ≤ 2 * (1/2:ℝ)^(d+1) := by
    have hp := sub_pos.mpr hd
    have e := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at e
    apply e.trans
    have hn : 0 ≤ localError β d := by unfold localError; positivity
    have eq : (1 - localError β d)⁻¹ - 1 = localError β d / (1 - localError β d) := by
      field_simp
      ring
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hh hn]
  obtain ⟨lo,hi⟩ := wilson_bounds a b c hβ hd s
  refine ⟨hd,lo,hi.trans ?_⟩
  unfold retention
  rw [Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 4*(s:ℝ)*(Fintype.card (EdgeRect a b c):ℝ))]

theorem localError_tendsto {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (localError β) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun d => by unfold localError; positivity) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1))
  have h : Tendsto (fun d : ℕ => ((d+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact (h.eventually (eventually_ge_atTop _)).mono fun d hd => localError_half hβ d hd

omit [NeZero a] [NeZero b] [NeZero c] in
theorem retention_tendsto {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (retention a b c β) atTop (𝓝 1) := by
  change Tendsto (fun d => (1-localError β d) ^ Fintype.card (EdgeRect a b c)) atTop (𝓝 1)
  simpa only [sub_zero, one_pow] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (localError_tendsto hβ)).pow
      (Fintype.card (EdgeRect a b c))

theorem wilson_strict_iff {β u : ℝ} (hβ : 0 ≤ β) (s : ℕ) [NeZero s] :
    wilsonDefect a b c β s < u ↔
      ∃ d : ℕ, localError β d < 1 ∧ wilsonUpper a b c β d s < u := by
  constructor
  · intro h
    have hc : Tendsto (fun d => wilsonDefect a b c β s - 4*s*log (retention a b c β d))
        atTop (𝓝 (wilsonDefect a b c β s)) := by
      have l := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp
        (retention_tendsto a b c hβ)
      simpa only [Function.comp_def, log_one, mul_zero, sub_zero] using
        (tendsto_const_nhds (x := wilsonDefect a b c β s)).sub (l.const_mul (4*(s:ℝ)))
    obtain ⟨d,hd,hu⟩ := (((localError_tendsto hβ).eventually_lt_const zero_lt_one).and
      (hc.eventually_lt_const h)).exists
    exact ⟨d,hd,((wilson_bounds a b c hβ hd s).2.trans_lt hu)⟩
  · rintro ⟨d,hd,hu⟩
    exact (wilson_bounds a b c hβ hd s).1.trans_lt hu

theorem wilson_pressure {β : ℝ} {s d : ℕ} [NeZero s] (hβ : 0 ≤ β)
    (hs : 3 ≤ s) (hd : localError β d < 1) (test : wilsonUpper (4*s) (4*s) (4*s) β d s ≤ 1/10) :
    rectDefect (64*s) β ≤ 1/1000 ∧
    ThermalBridge.pressure (wilsonLogRect 1 β) (192*s) ≤ 1/2000 := by
  have h := (wilson_bounds (4*s) (4*s) (4*s) hβ hd s).1.trans test
  obtain ⟨pass,pressure⟩ := defect_and_pressure_of_4corner_tenth (wilsonTori 1 (by decide) β hβ) hs
    (by simpa only [wilsonLogRect_apply (show 0 < 1 by decide), one_mul, wilsonDefect] using h)
  refine ⟨?_,pressure⟩
  rw [rectDefect_eq]
  unfold RigidityStep.Test at pass
  simpa only [wilsonLogRect_apply (show 0 < 1 by decide), one_mul] using pass

theorem wilson_gap {β a_time : ℝ} {s d N : ℕ} [NeZero s] [NeZero N]
    (hβ : 0 ≤ β) (ha : 0 < a_time) (hs : 3 ≤ s) (hN : 192*s ≤ N)
    (hd : localError β d < 1) (test : wilsonUpper (4*s) (4*s) (4*s) β d s ≤ 1/10) :
    TransferGap (wilsonPhysTransfer N N N β) (wilsonPhysVac N N N β) (wilsonTopEig N N N β)
      a_time (log (125/98) / (((64*s : ℕ) : ℝ) * a_time)) := by
  exact wilson_transferGap_of_defect (t := 64*s) (by omega) (by omega) hβ ha
    (wilson_pressure hβ hs hd test).1

end YMMassGap.GramTrace
