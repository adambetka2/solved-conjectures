module

public import SquareGap.Range.EvenMoment
public import SquareGap.Range.FieldProducts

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

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet
open YMMassGap.NonabelianRigidity

lemma psi_single (b : ℝ) : Real.log (single b) = psiSU2 (b ^ 2) := by
  let v : Fin 4 → ℝ := fun k => b * e0Vec k
  have h : qnormSq v = b ^ 2 := by simp [v, e0Vec, qnormSq, qdot]; ring
  have h' (u : SU2) : qdot u.1 v = b * SU2.normTrace u := by
    simp [qdot, v, e0Vec, SU2.normTrace]; ring
  have hu : su2Z v = single b := by
    unfold su2Z
    simp_rw [h']
    rfl
  rw [← h, ← log_su2Z_eq_psiSU2, hu]

lemma psi_diff {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => psiSU2 (t ^ 2)) (su2Mean x) x := by
  have hs : HasDerivAt (fun t : ℝ => t^2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have h := (deriv_psi (sq_pos_of_pos hx)).comp (h := fun t => t^2) x hs
  rw [psiSU2', Real.sqrt_sq hx.le] at h
  rw [div_mul_cancel₀ _ (by positivity)] at h
  exact h

lemma single_lower {b : ℝ} (hb : 0 ≤ b) : 1 + b ^ 2 / 8 ≤ single b := by
  apply (Real.log_le_log_iff (by positivity) (single_pos b)).mp
  rw [psi_single]
  apply sub_nonpos.mp
  refine no_rise (f := fun x => Real.log (1 + x ^ 2 / 8) - psiSU2 (x ^ 2))
    (Continuous.sub (by fun_prop (disch := intro x; positivity))
      (continuous_psi.comp (by fun_prop))) ?_ ?_ hb
  · rw [← psi_single, single_zero]
    simp
  intro x hx _
  have g : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2 / 8))
      (2*x / (x^2 + 8)) x := by
    convert (((((hasDerivAt_id' x).pow 2).div_const 8).const_add 1).log
      (by dsimp; positivity)) using 1
    norm_num
    field_simp
    ring
  refine ⟨_, g.sub (psi_diff hx), sub_neg.mpr (lt_of_lt_of_le ?_ (mean_bounds hx.le).1)⟩
  unfold lowMean
  field_simp
  ring_nf
  nlinarith [sq_pos_of_pos hx, pow_pos hx 4]

lemma single_upper {b : ℝ} (hb : 0 ≤ b) : single b ≤ Real.exp (b^2 / 8) := by
  apply (Real.log_le_iff_le_exp (single_pos b)).mp
  rw [psi_single]
  apply sub_nonpos.mp
  refine no_rise (f := fun x => psiSU2 (x ^ 2) - x ^ 2 / 8)
    ((continuous_psi.comp (by fun_prop)).sub (by fun_prop)) ?_ ?_ hb
  · rw [← psi_single, single_zero]
    simp
  intro x hx _
  refine ⟨_,(psi_diff hx).sub (((hasDerivAt_id' x).pow 2).div_const 8),
    sub_neg.mpr (lt_of_le_of_lt (mean_bounds hx.le).2 ?_)⟩
  norm_num [highMean]
  field_simp
  nlinarith [sq_pos_of_pos hx, pow_pos hx 4]

lemma small_mean {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 9 / 10) :
    0 ≤ su2Mean b ∧ su2Mean b ≤ 109 / 500 := by
  have h := scaled_mean 0 hb (hb.trans hu) hu
  constructor
  · rcases hb.eq_or_lt with rfl | h
    · exact mean_eq_zero.ge
    exact mean_nonneg h
  apply (mean_bounds hb).2.trans
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact h.trans (by norm_num [highMean])

lemma exp_end : Real.exp (81 / 200) ≤ 151 / 100 := by
  have hh := Real.add_one_le_exp (-(81 / 3200))
  rw [Real.exp_neg] at hh
  have h : Real.exp (81 / 3200) ≤ 3200 / 3119 := by
    have e := (le_inv_comm₀ (by norm_num : (0 : ℝ) < -(81 / 3200) + 1)
      (Real.exp_pos _)).mp hh
    exact e.trans (by norm_num)
  rw [show (81 / 200 : ℝ) = (16 : ℕ) * (81 / 3200 : ℝ) by norm_num,Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h 16).trans (by norm_num)

lemma single_double {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 9 / 10) :
    single (2*b) ≤ 1 + 63/100 * b^2 := by
  have hs : b^2 ≤ 81 / 100 := by nlinarith
  have h0 : 0 ≤ 1 - 100/81 * b^2 := by linarith
  have h1 : 0 ≤ 100/81 * b^2 := by positivity
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (81/200)) h0 h1 (by ring)
  simp only [smul_eq_mul, Real.exp_zero] at h
  rw [show (1 - 100/81 * b^2) * 0 + (100/81 * b^2) * (81/200) = (2*b)^2 / 8 by ring] at h
  apply (single_upper (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb)).trans
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left exp_end h1])

lemma small_variance {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 9 / 10) :
    single (2*b) / single b ^ 2 - 1 ≤ 1/4 ∧ symVar b ≤ (19 / 100)^2 := by
  have hs : b^2 ≤ 81 / 100 := by nlinarith
  have hl := pow_le_pow_left₀ (by positivity) (single_lower hb) 2
  have hh := single_double hb hu
  have hp := single_pos b
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b^2 - 81/100)]
  rw [symVar, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b^2 - 81/100)]

end Results.YMSquareBound.Range.Sheet
