module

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

namespace Results.YMSquareBound.Range

lemma moment_interval (V : Fin 4 → ℝ) (w : SU2) {t : ℝ} (ht : √(qnormSq V) ≤ t) :
    lowMean (t ^ 2) ≤ su2Expect V (fun u => qdot u.1 w.1 ^ 2) ∧
    su2Expect V (fun u => qdot u.1 w.1 ^ 2) ≤ 1 - 3 * lowMean (t ^ 2) := by
  let r := √(qnormSq V)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have aux := su2_vmf_quad_qdot_eq V w.1
  rw [qnormSq_su2, su2Expect_sub_cont V (fun u : SU2 => qdot u.1 w.1 ^ 2) (fun _ => 1 / 4 * 1)
    ((continuous_qdot_su2 w.1).pow 2) continuous_const, su2Expect_const_all] at aux
  have a0 := su2Aniso2_nonneg_all r0
  have a1 : su2Aniso2 r ≤ 1 - 4 * lowMean (t ^ 2) := by
    have d := lowMean_anti (sq_nonneg r) (sq_nonneg t) (pow_le_pow_left₀ r0 ht 2)
    rcases r0.eq_or_lt with h|h
    · rw [← h, su2Aniso2_zero]
      rw [← h] at d
      have : lowMean 0 = 1 / 4 := by norm_num [lowMean]
      norm_num [this] at d
      linarith
    have k := (mean_bounds h.le).1
    rw [su2Mean_eq_su2MeanCos] at k
    rw [su2Aniso2_eq_one_sub_four_meanCos_div h]
    refine sub_le_sub_left ((le_div_iff₀ h).mpr ?_) _
    linarith only [mul_le_mul_of_nonneg_right d h.le, k]
  let z := if r = 0 then (0 : ℝ) else (qdot V w.1 / r) ^ 2
  have z0 : 0 ≤ z := by unfold z; split <;> positivity
  have z1 : z ≤ 1 := by
    unfold z
    split_ifs with h
    · exact zero_le_one
    · have h' : 0 < r := lt_of_le_of_ne r0 (Ne.symm h)
      rw [div_pow, div_le_one (by positivity)]
      change _ ≤ (√(qnormSq V)) ^ 2
      rw [Real.sq_sqrt (qnormSq_nonneg V)]
      simpa only [qnormSq_su2, mul_one] using qdot_sq_le V w.1
  change _ - (1 / 4 * 1) = su2Aniso2 r * (z - 1 / 4 * 1) at aux
  have h1 := mul_nonneg a0 z0
  have h2 := mul_le_mul_of_nonneg_left z1 a0
  constructor <;> linarith only [a1, aux, h1, h2]

lemma discounted_exp {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-x) ≤ 1 - (1 - y) * x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have p := mul_le_mul_of_nonneg_right hxy hx
  have l : 0 ≤ 1 - (1 - y) * x := by nlinarith [sq_nonneg (x - 1)]
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) l
  linarith only [a, p, pow_nonneg hx 3, mul_le_mul_of_nonneg_right p hx]

lemma quadratic_shift {X Y q : SU2 → ℝ} (cX : Continuous X) (cY : Continuous Y) (cq : Continuous q)
    {c L U m M : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hq : ∀ u, q u ≤ 1)
    (bounds : ∀ u, 2 * L * q u ^ 2 ≤ Y u + c - X u ∧ Y u + c - X u ≤ 2 * U * q u ^ 2)
    (hu : ∀ u, -1 ≤ q u) (hpos : 0 < ∫ u, Real.exp (Y u) ∂su2Haar)
    (hl : m * (∫ u, Real.exp (Y u) ∂su2Haar) ≤ ∫ u, q u ^ 2 * Real.exp (Y u) ∂su2Haar)
    (hh : (∫ u, q u ^ 2 * Real.exp (Y u) ∂su2Haar) ≤ M * ∫ u, Real.exp (Y u) ∂su2Haar)
    (hs : 2 * L ≤ 1) :
    c - 2 * U * M ≤ Real.log (∫ u, Real.exp (X u) ∂su2Haar) - Real.log (∫ u, Real.exp (Y u) ∂su2Haar) ∧
    Real.log (∫ u, Real.exp (X u) ∂su2Haar) - Real.log (∫ u, Real.exp (Y u) ∂su2Haar) ≤
      c - 2 * L * (1 - 2 * L) * m := by
  have qi : Integrable (fun u => q u ^ 2 * Real.exp (Y u)) su2Haar := integrable_haar ((cq.pow 2).mul cY.rexp)
  have yi := integrable_haar cY.rexp
  constructor
  · have u0 (u : SU2) : X u ≤ Y u + c := by
      exact sub_nonneg.mp ((by positivity : 0 ≤ 2 * L * q u ^ 2).trans (bounds u).1)
    refine (log_shift (m := 2 * U * M) cX cY u0 ?_).1
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * U))
    rw [← integral_const_mul]
    refine integral_mono (integrable_haar (((cY.add continuous_const).sub cX).mul cY.rexp))
      (qi.const_mul _) fun u => ?_
    dsimp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bounds u).2 (Real.exp_pos _).le
  · set p := 2 * L * (1 - 2 * L)
    have p0 : 0 ≤ p := mul_nonneg (by positivity) (sub_nonneg.mpr hs)
    have step : ∀ u, Real.exp (X u) ≤ Real.exp c * (Real.exp (Y u) - p * (q u ^ 2 * Real.exp (Y u))) := by
      intro u
      have sq : q u ^ 2 ≤ 1 := by nlinarith [hq u, hu u]
      have h := discounted_exp (by positivity : 0 ≤ 2 * L * q u ^ 2)
        (mul_le_of_le_one_right (by positivity) sq)
      have e : X u ≤ c + (-(2 * L * q u ^ 2) + Y u) := by linarith [(bounds u).1]
      refine (Real.exp_le_exp.mpr e).trans ?_
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
        (by unfold p; ring)) (Real.exp_pos _).le
    have k := integral_mono (integrable_haar cX.rexp) ((yi.sub (qi.const_mul p)).const_mul (Real.exp c)) step
    simp only [Pi.sub_apply] at k
    rw [integral_const_mul, integral_sub yi (qi.const_mul p), integral_const_mul] at k
    have h1 := mul_le_mul_of_nonneg_left hl p0
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(p * m))) hpos.le
    have h3 : (∫ u, Real.exp (X u) ∂su2Haar) ≤ Real.exp (c - p * m) * ∫ u, Real.exp (Y u) ∂su2Haar := by
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact k.trans (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (Real.exp_pos _).le)
    have xp : 0 < ∫ u, Real.exp (X u) ∂su2Haar := by
      have v := singleLinkZ_pos (S := fun W : Unit → SU2 => X (W ())) (cX.comp (continuous_apply ())).measurable
        (bounded_of_continuous (cX.comp (continuous_apply ()))) () fun _ => 1
      simpa [singleLinkZ] using v
    have le := Real.log_le_log xp h3
    rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at le
    exact sub_le_iff_le_add.mpr le

lemma shift_field {X Y : SU2 → ℝ} (cX : Continuous X) (cY : Continuous Y)
    (w : SU2) (V : Fin 4 → ℝ) {a c L U t : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hs : 2 * L ≤ 1)
    (ht : √(qnormSq V) ≤ t) (aff : ∀ u, Y u = qdot u.1 V + a)
    (bounds : ∀ u, 2 * L * qdot u.1 w.1 ^ 2 ≤ Y u + c - X u ∧
      Y u + c - X u ≤ 2 * U * qdot u.1 w.1 ^ 2) :
    c - 2 * U * (1 - 3 * lowMean (t ^ 2)) ≤
      Real.log (∫ u, Real.exp (X u) ∂su2Haar) - Real.log (∫ u, Real.exp (Y u) ∂su2Haar) ∧
    Real.log (∫ u, Real.exp (X u) ∂su2Haar) - Real.log (∫ u, Real.exp (Y u) ∂su2Haar) ≤
      c - 2 * L * (1 - 2 * L) * lowMean (t ^ 2) := by
  have one (u : SU2) : |qdot u.1 w.1| ≤ 1 := by
    have h := qdot_sq_le u.1 w.1
    rw [qnormSq_su2, qnormSq_su2] at h
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have y0 : (∫ u, Real.exp (Y u) ∂su2Haar) = su2Z V * Real.exp a := by
    simp_rw [aff, Real.exp_add]
    rw [integral_mul_const]; rfl
  have p := mul_pos (weight_pos V) (Real.exp_pos a)
  have ex : (∫ u : SU2, qdot u.1 w.1 ^ 2 * Real.exp (Y u) ∂su2Haar) =
      su2Expect V (fun u => qdot u.1 w.1 ^ 2) * (∫ u, Real.exp (Y u) ∂su2Haar) := by
    rw [y0]
    simp_rw [aff, Real.exp_add, ← mul_assoc]
    rw [integral_mul_const, su2Expect, div_mul_cancel₀ _ (weight_pos V).ne']
  have pos : 0 < ∫ u, Real.exp (Y u) ∂su2Haar := y0.symm ▸ p
  have h := moment_interval V w ht
  exact quadratic_shift cX cY (continuous_qdot_su2 w.1) hL hU (fun u => (abs_le.mp (one u)).2) bounds
    (fun u => (abs_le.mp (one u)).1) pos ((mul_le_mul_of_nonneg_right h.1 pos.le).trans_eq ex.symm)
    (ex.trans_le (mul_le_mul_of_nonneg_right h.2 pos.le)) hs

end Results.YMSquareBound.Range
