module

public import SquareGap.Range.BesselOrder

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

variable {a b : ℝ}

lemma at_zero (n : ℕ) : su2WilsonRatio 0 (n+1) = 0 := by
  rw [su2WilsonRatio,← su2BesselI_sub_eq_wilsonCharCoeff]
  simp [su2BesselI_at_zero]

lemma step_mul (n : ℕ) (hb : 0 ≤ b) :
    su2WilsonRatio b (n+1) = su2WilsonRatio b n * step n b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,at_zero,step_zero,mul_zero]
  rw [su2WilsonRatio_eq_besselI_div h.ne',su2WilsonRatio_eq_besselI_div h.ne',step]
  have p := su2BesselI_pos (n+1) h
  have q := su2BesselI_pos 1 h
  field_simp

lemma step_first (hb : 0 ≤ b) : step 0 b = su2Mean b := by
  rw [← first_coeff,step_mul 0 hb,su2WilsonRatio_zero,one_mul]

lemma step_scale (n : ℕ) (ha : 0 ≤ a) (hb : a ≤ b) :
    step n a * su2Mean b ≤ step n b * su2Mean a := by
  rw [← step_first ha,← step_first (ha.trans hb)]
  rcases ha.eq_or_lt with h|h
  · rw [← h, step_zero,step_zero,zero_mul,mul_zero]
  exact (div_le_div_iff₀ (step_pos 0 h) (step_pos 0 (h.trans_le hb))).mp
    (quotient_mono n h (h.trans_le hb) hb)

lemma mean_ordered (ha : 0 ≤ a) (hb : a ≤ b) : su2Mean a ≤ su2Mean b := by
  rw [← step_first ha,← step_first (ha.trans hb)]
  exact step_mono 0 ha (ha.trans hb) hb

lemma mean_nn (hb : 0 ≤ b) : 0 ≤ su2Mean b := (step_first hb) ▸ step_nn 0 hb

lemma ratio_nn (hb : 0 ≤ b) (n : ℕ) : 0 ≤ su2WilsonRatio b n := by
  induction n with
  | zero => rw [su2WilsonRatio_zero]; exact zero_le_one
  | succ n ih =>
    rw [step_mul n hb]
    exact mul_nonneg ih (step_nn n hb)

theorem char_scale : CharScale := by
  intro a b ha hb n
  have h := ha.trans hb
  induction n with
  | zero => simp [su2WilsonRatio_zero]
  | succ n ih =>
    refine ⟨?_,ratio_nn h _,?_⟩
    · rw [step_mul n ha,step_mul n h,pow_succ,pow_succ,mul_mul_mul_comm,
        mul_mul_mul_comm (su2WilsonRatio b n)]
      exact mul_le_mul ih.1 (step_scale n ha hb)
        (mul_nonneg (step_nn _ ha) (mean_nn h))
        (mul_nonneg ih.2.1 (pow_nonneg (mean_nn ha) _))
    rw [step_mul n h,pow_succ]
    exact mul_le_mul ih.2.2 ((step_decreasing h (Nat.zero_le n)).trans_eq (step_first h))
      (step_nn n h) (pow_nonneg (mean_nn h) _)

lemma filtered_scale (ha : 0 ≤ a) (hb : a ≤ b) (N k : ℕ) :
    su2Mean b ^ N * su2WilsonRatio a (k+N) ≤ su2Mean a ^ N * su2WilsonRatio b (k+N) := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · have e := le_antisymm (hb.trans_eq h.symm) ha
    rw [← h,e]
  have p := (step_first h.le) ▸ step_pos 0 h
  refine (mul_le_mul_iff_right₀ (pow_pos p k)).mp ?_
  rw [← mul_assoc,← pow_add,← mul_assoc,mul_comm _ (su2Mean a ^ N)]
  have l := (char_scale ha hb (k+N)).1
  rw [mul_comm,mul_comm (su2WilsonRatio b _),pow_add (su2Mean a),mul_comm (su2Mean a ^ k)] at l
  exact l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mean_nn ha) (mean_ordered ha hb) k)
      (pow_nonneg (mean_nn ha) N)) (ratio_nn h.le _))

end Results.YMSquareBound.Range.Ball
